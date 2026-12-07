/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
import Mathlib

/-!
# Français 9118, f. 86 (view 92): Germain's objection to Gauss's composition of forms

The leaf contests the example of art. 243 of the *Disquisitiones arithmeticae*: Gauss composes
`(16, 3, 19)` with `(8, 1, 37)` and finds `(8, −1, 37)`; Germain finds `(13, −2, 23)` and writes
that there are always two forms resulting from the product of two given forms. This file proves
the mathematical statements of the short article on the leaf (`docs/fr-9118/article.tex` in
germain-project, sections « Le calcul » and « Directement ou indirectement »). This is finding
`fr-9118-composition-objection` of germain-project (`src/content/findings.ts`).

A form is a triple `(a, b, c)` standing for `ax² + bxy + cy²` (modern notation). Gauss's
`(a, b, c)` is `ax² + 2bxy + cy²`, the modern `(a, 2b, c)`, of determinant `b² − ac`; the
determinant `−295` is the discriminant `−1180`.

* Equivalence: `ProperEquiv`, `Equiv`; `ProperEquiv.refl`, `.symm`, `.trans`, and
  `ProperEquiv.dvd` (a common divisor of the coefficients is kept).
* Proposition « composée » (prop:compo): `dirichlet_identity`, `DirichletComposite`,
  `composite_one` (Gauss's result), `composite_two` (Germain's), `composite_three`,
  `composite_four` (`(5, 0, 59)` has order `2`), `opposite_equiv`, `not_equiv_8_13`;
  `DirichletComposite.opp` (opposite factors give the opposite composite), `composite_five`,
  `composite_six` (the four products of `(16, ±3, 19)` and `(8, ±1, 37)`).
* The period table of `g = (8, 1, 37)`: `period_two` … `period_eight`, the Dirichlet composite
  `g^k ∘ g = g^(k+1)` for `k = 1, …, 7` (with `period_seven = composite_one`).
* Proposition « réduites » (prop:reduites), the eight classes:
  - `reduced_forms_295`: the reduced properly primitive forms of determinant `−295` (Gauss's
    notation), and `reduced_forms_1180` (modern notation), the set `reduced1180`;
  - `le_ev_of_reduced`, `eq_one_of_ev_eq`: a reduced form takes no value below its first
    coefficient, and takes that value only at `±(1, 0)` when `a < c`;
  - `fst_eq_of_reduced`, `not_properEquiv_opposite` (and `'`), `reduced1180_pairwise`: two of
    the eight forms that are properly equivalent are equal; `card_reduced1180`;
  - `exists_reduced`, `exists_reduced_strict`: Gauss's reduction (art. 171), every positive
    definite form is properly equivalent to a reduced one (strong induction on `a`);
  - `classes_295`: every properly primitive positive definite form of determinant `−295` is
    properly equivalent to exactly one of the eight, hence there are exactly eight classes.
* Determinant `−11`, a smaller example: `reduced_forms_11` (`(1, 0, 11)`, `(3, ±1, 4)`),
  `composite_11_sq` (`(3, 1, 4) ∘ (3, 1, 4) = (3, −1, 4)`), `composite_11_opp`
  (`(3, −1, 4) ∘ (3, 1, 4) = (1, 0, 11)`), `not_equiv_3_1`.
* Proposition « deux » (prop:deux), as a statement on a commutative group: `prop_deux`,
  `prop_deux_pairs_eq_iff`.

Not formalised: the classes of determinant `−11` beyond the reduced forms (their pairwise
inequivalence and the reduction, done here for `−295` only); that composition is well defined on classes (art. 239 and 249), hence the group
structure of the eight classes, its cyclicity, and the identification of the opposite class with
the inverse (art. 249), which `prop_deux` assumes; Gauss's composition itself (art. 235–243),
for which Dirichlet's united forms stand; the distinction between direct and indirect
composition (art. 235).
-/

namespace Germain.Fr9118

/-! ## Forms and equivalence -/

/-- The value of the form `f` at `(x, y)`. -/
def ev (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- `g` is obtained from `f` by a substitution of determinant `1`. -/
def ProperEquiv (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ x y, ev g x y = ev f (α * x + β * y) (γ * x + δ * y)

/-- `g` is obtained from `f` by a substitution of determinant `±1`. -/
def Equiv (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ α β γ δ : ℤ, (α * δ - β * γ = 1 ∨ α * δ - β * γ = -1) ∧
    ∀ x y, ev g x y = ev f (α * x + β * y) (γ * x + δ * y)

namespace ProperEquiv

theorem refl (f : ℤ × ℤ × ℤ) : ProperEquiv f f :=
  ⟨1, 0, 0, 1, by norm_num, fun x y => by simp⟩

theorem symm {f g : ℤ × ℤ × ℤ} (h : ProperEquiv f g) : ProperEquiv g f := by
  obtain ⟨α, β, γ, δ, hd, h⟩ := h
  refine ⟨δ, -β, -γ, α, by linear_combination hd, fun x y => ?_⟩
  rw [h]
  congr 1
  · linear_combination -x * hd
  · linear_combination -y * hd

theorem trans {f g h : ℤ × ℤ × ℤ} (h₁ : ProperEquiv f g) (h₂ : ProperEquiv g h) :
    ProperEquiv f h := by
  obtain ⟨α, β, γ, δ, hd, h₁⟩ := h₁
  obtain ⟨α', β', γ', δ', hd', h₂⟩ := h₂
  refine ⟨α * α' + β * γ', α * β' + β * δ', γ * α' + δ * γ', γ * β' + δ * δ',
    by linear_combination (α' * δ' - β' * γ') * hd + hd', fun x y => ?_⟩
  rw [h₂, h₁]
  congr 1 <;> ring

/-- A common divisor of the coefficients of `f` divides every value of `f`. -/
theorem dvd_ev {d a b c : ℤ} (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) (x y : ℤ) :
    d ∣ ev (a, b, c) x y :=
  dvd_add (dvd_add (ha.mul_right _) ((hb.mul_right _).mul_right _)) (hc.mul_right _)

/-- A common divisor of the coefficients is a common divisor of the coefficients of every
properly equivalent form. -/
theorem dvd {d a b c a' b' c' : ℤ} (h : ProperEquiv (a, b, c) (a', b', c')) (ha : d ∣ a)
    (hb : d ∣ b) (hc : d ∣ c) : d ∣ a' ∧ d ∣ b' ∧ d ∣ c' := by
  obtain ⟨α, β, γ, δ, -, h⟩ := h
  have e := fun x y => (h x y).symm ▸ dvd_ev ha hb hc _ _
  have h10 := e 1 0
  have h01 := e 0 1
  have h11 := e 1 1
  simp only [ev] at h10 h01 h11
  norm_num at h10 h01 h11
  refine ⟨h10, ?_, h01⟩
  convert dvd_sub (dvd_sub h11 h10) h01 using 1
  ring

end ProperEquiv

/-! ## Composition after Dirichlet -/

/-- Dirichlet's composition identity for united forms `(a₁, B, a₂c)` and `(a₂, B, a₁c)`. -/
theorem dirichlet_identity (a₁ a₂ B c x y z w : ℤ) :
    ev (a₁, B, a₂ * c) x y * ev (a₂, B, a₁ * c) z w =
      ev (a₁ * a₂, B, c) (x * z - c * y * w) (a₁ * x * w + a₂ * y * z + B * y * w) := by
  simp only [ev]; ring

/-- `F` is the Dirichlet composite of `f` and `g`: they are properly equivalent to united
forms `(a₁, B, a₂c)`, `(a₂, B, a₁c)` with `gcd(a₁, a₂) = 1`, and `F` to `(a₁a₂, B, c)`. -/
def DirichletComposite (f g F : ℤ × ℤ × ℤ) : Prop :=
  ∃ a₁ a₂ B c : ℤ, Int.gcd a₁ a₂ = 1 ∧ ProperEquiv f (a₁, B, a₂ * c) ∧
    ProperEquiv g (a₂, B, a₁ * c) ∧ ProperEquiv (a₁ * a₂, B, c) F

/-- Gauss's `(16, 3, 19) ∘ (8, 1, 37) = (8, −1, 37)`. -/
theorem composite_one : DirichletComposite (16, 6, 19) (8, 2, 37) (8, -2, 37) :=
  ⟨19, 8, 146, 37, by norm_num,
    ⟨0, -1, 1, 4, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨1, 9, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, 0, 2, -1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- Germain's `(13, −2, 23)` is the composite of the *opposite* `(16, −3, 19)` with
`(8, 1, 37)`. -/
theorem composite_two : DirichletComposite (16, -6, 19) (8, 2, 37) (13, -4, 23) :=
  ⟨19, 8, 82, 13, by norm_num,
    ⟨0, -1, 1, 2, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨1, 5, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 3, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- `(13, −2, 23) = (8, −1, 37) ∘ (5, 0, 59)`. -/
theorem composite_three : DirichletComposite (8, -2, 37) (5, 0, 59) (13, -4, 23) :=
  ⟨8, 5, 30, 13, by norm_num,
    ⟨1, 2, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨1, 3, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- `(5, 0, 59)` composed with itself is the principal form: it has order `2`. -/
theorem composite_four : DirichletComposite (5, 0, 59) (5, 0, 59) (1, 0, 295) :=
  ⟨5, 59, 0, 1, by norm_num,
    ⟨1, 0, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 0, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 0, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- The opposite forms `(16, ±3, 19)` are improperly equivalent. -/
theorem opposite_equiv : Equiv (16, 6, 19) (16, -6, 19) :=
  ⟨1, 0, 0, -1, Or.inr (by norm_num), fun x y => by simp only [ev]; ring⟩

/-- **`(8, −1, 37)` and `(13, −2, 23)` are not equivalent, properly or improperly**: the first
represents `8`, the second does not. -/
theorem not_equiv_8_13 : ¬ Equiv (13, -4, 23) (8, -2, 37) := by
  rintro ⟨α, β, γ, δ, -, h⟩
  have h8 := h 1 0
  simp only [ev] at h8
  have : (13 * (α * 1 + β * 0) - 2 * (γ * 1 + δ * 0)) ^ 2 + 295 * (γ * 1 + δ * 0) ^ 2 = 104 := by
    linear_combination (-13) * h8
  have hγ : γ = 0 := by nlinarith [sq_nonneg (13 * α - 2 * γ), sq_nonneg γ]
  subst hγ
  have : 169 * α ^ 2 = 104 := by linear_combination this
  have : α ^ 2 ≤ 1 := by nlinarith
  have : α ^ 2 = 0 ∨ α ^ 2 = 1 := by
    have := sq_nonneg α; omega
  omega

/-- The opposite of a form: the sign of the middle coefficient changed. -/
def opp (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (f.1, -f.2.1, f.2.2)

theorem ProperEquiv.opp {f g : ℤ × ℤ × ℤ} (h : ProperEquiv f g) :
    ProperEquiv (opp f) (opp g) := by
  obtain ⟨α, β, γ, δ, hd, h⟩ := h
  refine ⟨α, -β, -γ, δ, by linear_combination hd, fun x y => ?_⟩
  have := h x (-y)
  simp only [ev, Germain.Fr9118.opp] at this ⊢
  linear_combination this

/-- Composing the opposites of two forms gives the opposite of their composite (art. 249,
for Dirichlet's composite). -/
theorem DirichletComposite.opp {f g F : ℤ × ℤ × ℤ} (h : DirichletComposite f g F) :
    DirichletComposite (opp f) (opp g) (opp F) := by
  obtain ⟨a₁, a₂, B, c, hg, h₁, h₂, h₃⟩ := h
  exact ⟨a₁, a₂, -B, c, hg, h₁.opp, h₂.opp, h₃.opp⟩

/-- `(16, −3, 19) ∘ (8, −1, 37) = (8, 1, 37)`, the opposite of Gauss's product. -/
theorem composite_five : DirichletComposite (16, -6, 19) (8, -2, 37) (8, 2, 37) :=
  composite_one.opp

/-- `(16, 3, 19) ∘ (8, −1, 37) = (13, 2, 23)`, the opposite of Germain's product. -/
theorem composite_six : DirichletComposite (16, 6, 19) (8, -2, 37) (13, 4, 23) :=
  composite_two.opp

/-! ## The period table of `g = (8, 1, 37)`

In Gauss's notation, `g = (8, 1, 37)`, `g² = (16, −3, 19)`, `g³ = (13, −2, 23)`,
`g⁴ = (5, 0, 59)`, `g⁵ = (13, 2, 23)`, `g⁶ = (16, 3, 19)`, `g⁷ = (8, −1, 37)`,
`g⁸ = (1, 0, 295)`. Each step `g^k ∘ g = g^(k+1)` is a Dirichlet composite, with the united
forms and substitutions given in each proof. -/

/-- `g ∘ g = g² = (16, −3, 19)`: united forms `(37, 146, 152)`, `(8, 146, 703)`. -/
theorem period_two : DirichletComposite (8, 2, 37) (8, 2, 37) (16, -6, 19) :=
  ⟨37, 8, 146, 19, by norm_num,
    ⟨0, -1, 1, 2, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, -9, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, 0, 4, -1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- `g² ∘ g = g³ = (13, −2, 23)`: Germain's product, `composite_two`. -/
theorem period_three : DirichletComposite (16, -6, 19) (8, 2, 37) (13, -4, 23) :=
  composite_two

/-- `g³ ∘ g = g⁴ = (5, 0, 59)`. -/
theorem period_four : DirichletComposite (13, -4, 23) (8, 2, 37) (5, 0, 59) :=
  ⟨13, 8, -30, 5, by norm_num,
    ⟨-1, 1, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, 2, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, -3, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- `g⁴ ∘ g = g⁵ = (13, 2, 23)`. -/
theorem period_five : DirichletComposite (5, 0, 59) (8, 2, 37) (13, 4, 23) :=
  ⟨5, 8, -30, 13, by norm_num,
    ⟨-1, 3, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, 2, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, -1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- `g⁵ ∘ g = g⁶ = (16, 3, 19)`. -/
theorem period_six : DirichletComposite (13, 4, 23) (8, 2, 37) (16, 6, 19) :=
  ⟨13, 8, 82, 19, by norm_num,
    ⟨-1, -3, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, -5, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, 0, 2, -1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- `g⁶ ∘ g = g⁷ = (8, −1, 37)`: Gauss's example, `composite_one`. -/
theorem period_seven : DirichletComposite (16, 6, 19) (8, 2, 37) (8, -2, 37) :=
  composite_one

/-- `g⁷ ∘ g = g⁸ = (1, 0, 295)`, the principal form. -/
theorem period_eight : DirichletComposite (8, -2, 37) (8, 2, 37) (1, 0, 295) :=
  ⟨8, 37, -2, 1, by norm_num,
    ⟨-1, 0, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 0, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, -1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-! ## The eight classes -/

set_option maxHeartbeats 4000000 in
/-- **The reduced properly primitive forms of determinant `−295`** (Gauss's convention
`(a, b, c)`, `b² − ac = −295`, `|2b| ≤ a ≤ c`, `b ≥ 0` if `|2b| = a` or `a = c`,
`gcd(a, 2b, c) = 1`) are the eight `(1,0,295)`, `(5,0,59)`, `(8,±1,37)`, `(13,±2,23)`,
`(16,±3,19)`. -/
theorem reduced_forms_295 (a b c : ℤ) (hD : b ^ 2 - a * c = -295) (ha : 0 < a)
    (hb : |2 * b| ≤ a) (hac : a ≤ c) (hbd : |2 * b| = a ∨ a = c → 0 ≤ b)
    (hprim : Int.gcd (Int.gcd a (2 * b)) c = 1) :
    (a, b, c) ∈ ({(1, 0, 295), (5, 0, 59), (8, 1, 37), (8, -1, 37), (13, 2, 23), (13, -2, 23),
      (16, 3, 19), (16, -3, 19)} : Finset (ℤ × ℤ × ℤ)) := by
  have hb' : -a ≤ 2 * b ∧ 2 * b ≤ a := abs_le.mp hb
  have ha19 : a ≤ 19 := by nlinarith
  have hb9 : -9 ≤ b ∧ b ≤ 9 := by omega
  obtain ⟨hb1, hb2⟩ := hb9
  have hc : c = (b ^ 2 + 295) / a := by
    rw [show b ^ 2 + 295 = a * c by linarith, Int.mul_ediv_cancel_left _ ha.ne']
  subst hc
  interval_cases a <;> interval_cases b <;> revert hD hprim hbd hac hb' <;> norm_num

/-- The eight reduced forms, in modern notation. -/
def reduced1180 : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 295), (5, 0, 59), (8, 2, 37), (8, -2, 37), (13, 4, 23), (13, -4, 23), (16, 6, 19),
    (16, -6, 19)}

theorem card_reduced1180 : reduced1180.card = 8 := by decide

/-- `reduced_forms_295` in modern notation: the reduced properly primitive forms of
discriminant `−1180`. -/
theorem reduced_forms_1180 (a b c : ℤ) (hD : b ^ 2 - 4 * a * c = -1180) (ha : 0 < a)
    (hb : |b| ≤ a) (hac : a ≤ c) (hbd : |b| = a ∨ a = c → 0 ≤ b)
    (hprim : Int.gcd (Int.gcd a b) c = 1) : (a, b, c) ∈ reduced1180 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' b
  · have h := reduced_forms_295 a k c
      (mul_left_cancel₀ four_ne_zero (by linear_combination hD)) ha hb hac
      (fun h => by have := hbd h; omega) hprim
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> decide
  · have : 2 * (2 * k ^ 2 + 2 * k - 2 * a * c) = -1181 := by linear_combination hD
    omega

/-- A form `(a, b, c)` with `|b| ≤ a` is at least `a (x² − |xy| + y²) + (c − a) y²`. -/
theorem le_ev_of_reduced' {a b c : ℤ} (hb : |b| ≤ a) (x y : ℤ) :
    a * (x ^ 2 - |x * y| + y ^ 2) + (c - a) * y ^ 2 ≤ ev (a, b, c) x y := by
  have h1 : -(|b| * |x * y|) ≤ b * (x * y) := by
    rw [← abs_mul]; exact neg_abs_le _
  have : |b| * |x * y| ≤ a * |x * y| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  simp only [ev]
  nlinarith

/-- `x² − |xy| + y² ≥ 1` for integers `x, y` not both zero. -/
theorem one_le_sq_sub_abs_add_sq {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    1 ≤ x ^ 2 - |x * y| + y ^ 2 := by
  rw [abs_mul, ← sq_abs x, ← sq_abs y]
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have : 0 < |x| ∨ 0 < |y| := by simpa [abs_pos] using hxy
  rcases le_total |x| |y| with h | h <;> rcases this with h' | h' <;> nlinarith

/-- **A reduced form takes no nonzero value below its first coefficient.** -/
theorem le_ev_of_reduced {a b c : ℤ} (hb : |b| ≤ a) (hac : a ≤ c) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : a ≤ ev (a, b, c) x y := by
  have := le_ev_of_reduced' (c := c) hb x y
  have := one_le_sq_sub_abs_add_sq hxy
  have := (abs_nonneg b).trans hb
  nlinarith [sq_nonneg y]

/-- If `a < c`, a reduced form `(a, b, c)` takes the value `a` only at `±(1, 0)`. -/
theorem eq_one_of_ev_eq {a b c : ℤ} (ha : 0 < a) (hb : |b| ≤ a) (hac : a < c) {x y : ℤ}
    (h : ev (a, b, c) x y = a) : y = 0 ∧ x ^ 2 = 1 := by
  have hy : y = 0 := by
    by_contra hy
    have := le_ev_of_reduced' (c := c) hb x y
    have := one_le_sq_sub_abs_add_sq (x := x) (Or.inr hy)
    have := pow_pos (abs_pos.mpr hy) 2
    rw [sq_abs] at this
    nlinarith
  subst hy
  simp only [ev] at h
  exact ⟨rfl, by nlinarith⟩

/-- **Two properly equivalent reduced forms have the same first coefficient**, their common
minimum. -/
theorem fst_eq_of_reduced {a b c a' b' c' : ℤ} (h : ProperEquiv (a, b, c) (a', b', c'))
    (hb : |b| ≤ a) (hac : a ≤ c) (hb' : |b'| ≤ a') (hac' : a' ≤ c') : a = a' := by
  have key : ∀ {a b c a' b' c' : ℤ}, ProperEquiv (a, b, c) (a', b', c') → |b| ≤ a → a ≤ c →
      a ≤ a' := by
    intro a b c a' b' c' h hb hac
    obtain ⟨α, β, γ, δ, hd, h⟩ := h
    have h10 := h 1 0
    simp only [ev] at h10
    have hne : α ≠ 0 ∨ γ ≠ 0 := by
      by_contra! h; obtain ⟨rfl, rfl⟩ := h; simp at hd
    have := le_ev_of_reduced hb hac hne
    simp only [ev] at this
    linarith
  exact le_antisymm (key h hb hac) (key h.symm hb' hac')

/-- **A form `(a, b, c)` with `0 < b < a < c` is not properly equivalent to its opposite.**
A proper substitution must send `(1, 0)` to `±(1, 0)`, then `b` changes by a multiple of `2a`. -/
theorem not_properEquiv_opposite {a b c : ℤ} (hb : 0 < b) (hba : b < a) (hac : a < c) :
    ¬ ProperEquiv (a, b, c) (a, -b, c) := by
  rintro ⟨α, β, γ, δ, hd, h⟩
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [ev] at h10 h01 h11
  obtain ⟨rfl, hα⟩ := eq_one_of_ev_eq (x := α) (y := γ) (by omega)
    (by rw [abs_of_pos hb]; omega) hac (by simp only [ev]; linear_combination -h10)
  have hδ : α = δ := by nlinarith
  subst hδ
  have : b = -(a * (α * β)) := by nlinarith
  have : α * β ≠ 0 := by rintro h; simp [h] at this; omega
  rcases lt_or_gt_of_ne this with h | h <;> nlinarith

theorem not_properEquiv_opposite' {a b c : ℤ} (hb : 0 < b) (hba : b < a) (hac : a < c) :
    ¬ ProperEquiv (a, -b, c) (a, b, c) :=
  fun h => not_properEquiv_opposite hb hba hac h.symm

/-- **The eight reduced forms are pairwise not properly equivalent.** -/
theorem reduced1180_pairwise {f g : ℤ × ℤ × ℤ} (hf : f ∈ reduced1180) (hg : g ∈ reduced1180)
    (h : ProperEquiv f g) : f = g := by
  simp only [reduced1180, Finset.mem_insert, Finset.mem_singleton] at hf hg
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (refine absurd (fst_eq_of_reduced h ?_ ?_ ?_ ?_) ?_ <;> norm_num; done)
    | (refine absurd h (not_properEquiv_opposite ?_ ?_ ?_) <;> norm_num; done)
    | (refine absurd h (not_properEquiv_opposite' ?_ ?_ ?_) <;> norm_num)

/-- **Gauss's reduction (art. 171).** Every positive definite form is properly equivalent to a
form `(a', b', c')` with `|b'| ≤ a' ≤ c'` and the same discriminant. -/
theorem exists_reduced (n : ℕ) : ∀ a b c : ℤ, a.toNat = n → 0 < a → b ^ 2 - 4 * a * c < 0 →
    ∃ a' b' c', ProperEquiv (a, b, c) (a', b', c') ∧ |b'| ≤ a' ∧ a' ≤ c' ∧
      b' ^ 2 - 4 * a' * c' = b ^ 2 - 4 * a * c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn ha hD
  -- translate `x ↦ x + t y` so that `−a < b + 2at ≤ a`
  set t := (a - b) / (2 * a)
  have hr := Int.emod_add_ediv_mul (a - b) (2 * a)
  have hr0 := Int.emod_nonneg (a - b) (by omega : 2 * a ≠ 0)
  have hr1 := Int.emod_lt_of_pos (a - b) (by omega : 0 < 2 * a)
  have h₁ : ProperEquiv (a, b, c) (a, b + 2 * a * t, a * t ^ 2 + b * t + c) :=
    ⟨1, t, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩
  have hb₁ : |b + 2 * a * t| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hD₁ : (b + 2 * a * t) ^ 2 - 4 * a * (a * t ^ 2 + b * t + c) = b ^ 2 - 4 * a * c := by
    ring
  rcases le_or_gt a (a * t ^ 2 + b * t + c) with hc | hc
  · exact ⟨_, _, _, h₁, hb₁, hc, hD₁⟩
  -- otherwise exchange `x` and `y`: the first coefficient decreases
  have hc0 : 0 < a * t ^ 2 + b * t + c := by nlinarith [sq_nonneg (b + 2 * a * t)]
  have h₂ : ProperEquiv (a, b + 2 * a * t, a * t ^ 2 + b * t + c)
      (a * t ^ 2 + b * t + c, -(b + 2 * a * t), a) :=
    ⟨0, -1, 1, 0, by norm_num, fun x y => by simp only [ev]; ring⟩
  obtain ⟨a', b', c', h₃, hb', hac', hD'⟩ := ih _ (by omega) (a * t ^ 2 + b * t + c) (-(b + 2 * a * t)) a rfl hc0
    (by linear_combination hD₁ + hD)
  exact ⟨a', b', c', (h₁.trans h₂).trans h₃, hb', hac', by rw [hD', ← hD₁]; ring⟩

/-- Gauss's reduced forms (art. 171): moreover `b' ≥ 0` if `|b'| = a'` or `a' = c'`. -/
theorem exists_reduced_strict {a b c : ℤ} (ha : 0 < a) (hD : b ^ 2 - 4 * a * c < 0) :
    ∃ a' b' c', ProperEquiv (a, b, c) (a', b', c') ∧ |b'| ≤ a' ∧ a' ≤ c' ∧
      (|b'| = a' ∨ a' = c' → 0 ≤ b') ∧ b' ^ 2 - 4 * a' * c' = b ^ 2 - 4 * a * c := by
  obtain ⟨a', b', c', h, hb, hac, hD'⟩ := exists_reduced _ a b c rfl ha hD
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rcases le_or_gt 0 b' with h0 | h0
  · exact ⟨a', b', c', h, hb, hac, fun _ => h0, hD'⟩
  rcases eq_or_ne b' (-a') with rfl | hne
  · -- `(a, −a, c) ~ (a, a, c)` by `x ↦ x + y`
    refine ⟨a', a', c', h.trans ⟨1, 1, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
      by rw [abs_of_nonneg (by omega)], hac, fun _ => by omega, by rw [← hD']; ring⟩
  rcases eq_or_ne a' c' with rfl | hc
  · -- `(a, b, a) ~ (a, −b, a)` by exchanging `x` and `y`
    exact ⟨a', -b', a', h.trans ⟨0, -1, 1, 0, by norm_num, fun x y => by simp only [ev]; ring⟩,
      by rwa [abs_neg], le_rfl, fun _ => by omega, by rw [← hD']; ring⟩
  · refine ⟨a', b', c', h, hb, hac, fun h' => absurd h' ?_, hD'⟩
    rw [abs_of_neg h0]
    omega

/-- **Exactly eight classes.** Every properly primitive positive definite form of determinant
`−295` (modern `(a, b, c)`, `b² − 4ac = −1180`, `a > 0`, `gcd(a, b, c) = 1`) is properly
equivalent to exactly one of the eight reduced forms. -/
theorem classes_295 {a b c : ℤ} (ha : 0 < a) (hD : b ^ 2 - 4 * a * c = -1180)
    (hprim : Int.gcd (Int.gcd a b) c = 1) :
    ∃! g, g ∈ reduced1180 ∧ ProperEquiv (a, b, c) g := by
  obtain ⟨a', b', c', h, hb, hac, hbd, hD'⟩ := exists_reduced_strict ha (by rw [hD]; norm_num)
  -- the gcd is kept by proper equivalence
  have hprim' : Int.gcd (Int.gcd a' b') c' = 1 := by
    set d : ℤ := ((Int.gcd (Int.gcd a' b') c' : ℕ) : ℤ)
    have hd₁ : d ∣ Int.gcd a' b' := Int.gcd_dvd_left ..
    obtain ⟨da, db, dc⟩ := h.symm.dvd (hd₁.trans (Int.gcd_dvd_left ..))
      (hd₁.trans (Int.gcd_dvd_right ..)) (Int.gcd_dvd_right ..)
    have : d ∣ ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_coe_gcd da db) dc
    rw [hprim] at this
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp this)
  have hmem := reduced_forms_1180 a' b' c' (by rw [hD', hD])
    (by have := (abs_nonneg b').trans hb; nlinarith [sq_nonneg b']) hb hac hbd hprim'
  exact ⟨_, ⟨hmem, h⟩, fun g ⟨hg, h'⟩ => (reduced1180_pairwise hg hmem (h'.symm.trans h))⟩

/-! ## Determinant `−11`

A smaller example of the same phenomenon: the three classes of determinant `−11` (Gauss's
`(1, 0, 11)`, `(3, ±1, 4)`, modern `(1, 0, 11)`, `(3, ±2, 4)`) form a group of order `3`, in
which `(3, 1, 4)` composed with itself is its opposite `(3, −1, 4)`, and composed with its
opposite is the principal form. -/

/-- **The reduced properly primitive forms of determinant `−11`** (Gauss's convention, as in
`reduced_forms_295`) are `(1, 0, 11)`, `(3, 1, 4)`, `(3, −1, 4)`. -/
theorem reduced_forms_11 (a b c : ℤ) (hD : b ^ 2 - a * c = -11) (ha : 0 < a)
    (hb : |2 * b| ≤ a) (hac : a ≤ c) (hbd : |2 * b| = a ∨ a = c → 0 ≤ b)
    (hprim : Int.gcd (Int.gcd a (2 * b)) c = 1) :
    (a, b, c) ∈ ({(1, 0, 11), (3, 1, 4), (3, -1, 4)} : Finset (ℤ × ℤ × ℤ)) := by
  have hb' : -a ≤ 2 * b ∧ 2 * b ≤ a := abs_le.mp hb
  have ha3 : a ≤ 3 := by nlinarith
  have hb1 : -1 ≤ b ∧ b ≤ 1 := by omega
  obtain ⟨hb1, hb2⟩ := hb1
  have hc : c = (b ^ 2 + 11) / a := by
    rw [show b ^ 2 + 11 = a * c by linarith, Int.mul_ediv_cancel_left _ ha.ne']
  subst hc
  interval_cases a <;> interval_cases b <;> revert hD hprim hbd hac hb' <;> norm_num

/-- `(3, 1, 4) ∘ (3, 1, 4) = (3, −1, 4)`: united forms `(3, 7, 20)`, `(4, 7, 15)` (Gauss's
notation), composite `(12, 7, 5)`. -/
theorem composite_11_sq : DirichletComposite (3, 2, 4) (3, 2, 4) (3, -2, 4) :=
  ⟨3, 4, 14, 5, by norm_num,
    ⟨-1, -2, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 2, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, 1, 1, -2, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- `(3, −1, 4) ∘ (3, 1, 4) = (1, 0, 11)`: a form composed with its opposite gives the
principal form. -/
theorem composite_11_opp : DirichletComposite (3, -2, 4) (3, 2, 4) (1, 0, 11) :=
  ⟨3, 4, -2, 1, by norm_num,
    ⟨-1, 0, 0, -1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 0, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, -1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- **`(3, −1, 4)` and `(1, 0, 11)` are not equivalent, properly or improperly**: the second
represents `1`, the first does not. -/
theorem not_equiv_3_1 : ¬ Equiv (3, -2, 4) (1, 0, 11) := by
  rintro ⟨α, β, γ, δ, -, h⟩
  have h1 := h 1 0
  simp only [ev] at h1
  have : (3 * α - γ) ^ 2 + 11 * γ ^ 2 = 3 := by linear_combination (-3) * h1
  have hγ : γ = 0 := by nlinarith [sq_nonneg (3 * α - γ), sq_nonneg γ]
  subst hγ
  have : 9 * α ^ 2 = 3 := by linear_combination this
  omega

/-! ## Proposition « deux »

In the group of classes, the opposite class `K̄` is the inverse `K⁻¹` (art. 249): this
identification is assumed here, not proved. The four products of an element of `{K, K⁻¹}` and
an element of `{L, L⁻¹}` form the two pairs of opposite classes `{KL, (KL)⁻¹}` and
`{KL⁻¹, (KL⁻¹)⁻¹}`, and these coincide if and only if `K` or `L` is ambiguous, equal to its own
inverse. -/

/-- The four products of `{K, K⁻¹}` and `{L, L⁻¹}` are the two pairs `{KL, (KL)⁻¹}` and
`{KL⁻¹, (KL⁻¹)⁻¹}`. -/
theorem prop_deux {G : Type*} [CommGroup G] (K L : G) :
    Set.image2 (· * ·) {K, K⁻¹} {L, L⁻¹} =
      ({K * L, (K * L)⁻¹} : Set G) ∪ {K * L⁻¹, (K * L⁻¹)⁻¹} := by
  ext; simp only [Set.image2_insert_left, Set.image2_singleton_left, Set.image_insert_eq,
    Set.image_singleton, mul_inv, inv_inv]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **The two pairs coincide if and only if `K² = 1` or `L² = 1`.** -/
theorem prop_deux_pairs_eq_iff {G : Type*} [CommGroup G] (K L : G) :
    ({K * L, (K * L)⁻¹} : Set G) = {K * L⁻¹, (K * L⁻¹)⁻¹} ↔ K ^ 2 = 1 ∨ L ^ 2 = 1 := by
  simp only [sq, mul_eq_one_iff_eq_inv]
  constructor
  · intro h
    have : K * L ∈ ({K * L⁻¹, (K * L⁻¹)⁻¹} : Set G) := h ▸ Set.mem_insert _ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h
    · exact Or.inr (mul_left_cancel h)
    · rw [mul_inv, inv_inv] at h
      exact Or.inl (mul_right_cancel h)
  · rintro (h | h)
    · rw [mul_inv, mul_inv, inv_inv, ← h, Set.pair_comm]
    · rw [← h]

end Germain.Fr9118
