-- Prove2me | Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
-- name    : HodgeComputerFPT_Monomials
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:54:44.609236+00:00
-- url     : https://prove2.me/theorems/e2f35b51-8873-5055-8808-d4deba2702b0
-- title:
--   Four-plus-two residual: 4-variable monomial bases and universal family
-- statement:
--   Defines the 4-variable `σ`-odd Jacobian basis `B6` (32 degree-6 monomials) and
--   `B12` (16 degree-12 monomials), the 44-monomial `σ`-even degree-6 family `E44`
--   and its 36-monomial bounded tangent subset `E36`, the universal polynomial
--   `universalH`, the Fermat specialization `fermatH`, and the exact rational
--   coefficients of `four-plus-two-residual`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptMonomials.lean

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Defs

/-!
# Four-plus-two residual: 4-variable monomial bases and universal family

Defines the 4-variable `σ`-odd Jacobian basis `B6` (32 degree-6 monomials) and
`B12` (16 degree-12 monomials), the 44-monomial `σ`-even degree-6 family `E44`
and its 36-monomial bounded tangent subset `E36`, the universal polynomial
`universalH`, the Fermat specialization `fermatH`, and the exact rational
coefficients of `four-plus-two-residual`.
-/

set_option autoImplicit false

namespace FptMonomials

open MvPolynomial

/-- Exponent tuple for the 4 core variables `(x0, x1, y0, y1)`. -/
abbrev Tuple := Fin 4 → ℕ

/-- Finitely supported exponent for `MvPolynomial (Fin 4)`. -/
abbrev Exp := Fin 4 →₀ ℕ

noncomputable def toExp (a : Tuple) : Exp := Finsupp.equivFunOnFinite.symm a

@[simp] theorem toExp_apply (a : Tuple) (i : Fin 4) : toExp a i = a i := rfl

theorem toExp_injective : Function.Injective toExp :=
  Finsupp.equivFunOnFinite.symm.injective

theorem toExp_add (a b : Tuple) : toExp (fun i => a i + b i) = toExp a + toExp b := by
  ext i; rfl

theorem toExp_zero : toExp (fun _ => 0) = 0 := by
  ext i; rfl

theorem toExp_single (i : Fin 4) (n : ℕ) :
    toExp (Function.update (fun _ => 0) i n) = Finsupp.single i n := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

def totalDeg (a : Tuple) : ℕ := a 0 + a 1 + a 2 + a 3

def yParity (a : Tuple) : ℕ := (a 2 + a 3) % 2

/-- Strict lexicographic order on 4-tuples of natural numbers. -/
def lexLt (a b : Tuple) : Prop :=
  a 0 < b 0 ∨
  (a 0 = b 0 ∧ a 1 < b 1) ∨
  (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 < b 2) ∨
  (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 < b 3)

instance (a b : Tuple) : Decidable (lexLt a b) := by
  unfold lexLt; infer_instance

theorem lexLt_add_right {a b c : Tuple} (h : lexLt a b) :
    lexLt (fun i => a i + c i) (fun i => b i + c i) := by
  unfold lexLt at h ⊢
  dsimp only
  omega

theorem lexLt_irrefl (a : Tuple) : ¬ lexLt a a := by
  unfold lexLt; omega

theorem lexLt_asymm {a b : Tuple} (h : lexLt a b) : ¬ lexLt b a := by
  unfold lexLt at h ⊢; omega

/-- The 32 `σ`-odd degree-6 Fermat Jacobian monomials (exponents `≤ 4`), in lex order. -/
def B6 : Fin 32 → Tuple :=
  ![![0, 1, 1, 4], ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 1, 4, 1],
    ![0, 3, 0, 3], ![0, 3, 1, 2], ![0, 3, 2, 1], ![0, 3, 3, 0],
    ![1, 0, 1, 4], ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 0, 4, 1],
    ![1, 2, 0, 3], ![1, 2, 1, 2], ![1, 2, 2, 1], ![1, 2, 3, 0],
    ![1, 4, 0, 1], ![1, 4, 1, 0], ![2, 1, 0, 3], ![2, 1, 1, 2],
    ![2, 1, 2, 1], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0],
    ![3, 0, 0, 3], ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 0, 3, 0],
    ![3, 2, 0, 1], ![3, 2, 1, 0], ![4, 1, 0, 1], ![4, 1, 1, 0]]

/-- The 16 `σ`-odd degree-12 Fermat Jacobian monomials (exponents `≤ 4`), in lex order. -/
def B12 : Fin 16 → Tuple :=
  ![![1, 4, 3, 4], ![1, 4, 4, 3], ![2, 3, 3, 4], ![2, 3, 4, 3],
    ![3, 2, 3, 4], ![3, 2, 4, 3], ![3, 4, 1, 4], ![3, 4, 2, 3],
    ![3, 4, 3, 2], ![3, 4, 4, 1], ![4, 1, 3, 4], ![4, 1, 4, 3],
    ![4, 3, 1, 4], ![4, 3, 2, 3], ![4, 3, 3, 2], ![4, 3, 4, 1]]

/-- The 36 `σ`-even degree-6 tangent monomials with all exponents `≤ 4`, in lex order. -/
def E36 : Fin 36 → Tuple :=
  ![![0, 0, 2, 4], ![0, 0, 3, 3], ![0, 0, 4, 2], ![0, 2, 0, 4],
    ![0, 2, 1, 3], ![0, 2, 2, 2], ![0, 2, 3, 1], ![0, 2, 4, 0],
    ![0, 4, 0, 2], ![0, 4, 1, 1], ![0, 4, 2, 0], ![1, 1, 0, 4],
    ![1, 1, 1, 3], ![1, 1, 2, 2], ![1, 1, 3, 1], ![1, 1, 4, 0],
    ![1, 3, 0, 2], ![1, 3, 1, 1], ![1, 3, 2, 0], ![2, 0, 0, 4],
    ![2, 0, 1, 3], ![2, 0, 2, 2], ![2, 0, 3, 1], ![2, 0, 4, 0],
    ![2, 2, 0, 2], ![2, 2, 1, 1], ![2, 2, 2, 0], ![2, 4, 0, 0],
    ![3, 1, 0, 2], ![3, 1, 1, 1], ![3, 1, 2, 0], ![3, 3, 0, 0],
    ![4, 0, 0, 2], ![4, 0, 1, 1], ![4, 0, 2, 0], ![4, 2, 0, 0]]

/-- All 44 `σ`-even degree-6 monomials in 4 variables, in lex order. -/
def E44 : Fin 44 → Tuple :=
  ![![0, 0, 0, 6], ![0, 0, 1, 5], ![0, 0, 2, 4], ![0, 0, 3, 3],
    ![0, 0, 4, 2], ![0, 0, 5, 1], ![0, 0, 6, 0], ![0, 2, 0, 4],
    ![0, 2, 1, 3], ![0, 2, 2, 2], ![0, 2, 3, 1], ![0, 2, 4, 0],
    ![0, 4, 0, 2], ![0, 4, 1, 1], ![0, 4, 2, 0], ![0, 6, 0, 0],
    ![1, 1, 0, 4], ![1, 1, 1, 3], ![1, 1, 2, 2], ![1, 1, 3, 1],
    ![1, 1, 4, 0], ![1, 3, 0, 2], ![1, 3, 1, 1], ![1, 3, 2, 0],
    ![1, 5, 0, 0], ![2, 0, 0, 4], ![2, 0, 1, 3], ![2, 0, 2, 2],
    ![2, 0, 3, 1], ![2, 0, 4, 0], ![2, 2, 0, 2], ![2, 2, 1, 1],
    ![2, 2, 2, 0], ![2, 4, 0, 0], ![3, 1, 0, 2], ![3, 1, 1, 1],
    ![3, 1, 2, 0], ![3, 3, 0, 0], ![4, 0, 0, 2], ![4, 0, 1, 1],
    ![4, 0, 2, 0], ![4, 2, 0, 0], ![5, 1, 0, 0], ![6, 0, 0, 0]]

/-- Inclusion of the 36 bounded tangent directions into the 44 family parameters. -/
def tangentIdx : Fin 36 → Fin 44 :=
  ![2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22,
    23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]

/-- The 48-element frame label type: 32 upper (`B6`) and 16 lower (`B12`). -/
abbrev Label := Fin 32 ⊕ Fin 16

def labelTuple : Label → Tuple
  | .inl i => B6 i
  | .inr j => B12 j

def labelPole : Label → ℕ
  | .inl _ => 1
  | .inr _ => 2

theorem B6_deg : ∀ i : Fin 32, totalDeg (B6 i) = 6 := by decide
theorem B6_odd : ∀ i : Fin 32, yParity (B6 i) = 1 := by decide
theorem B6_le_four : ∀ (i : Fin 32) (k : Fin 4), B6 i k ≤ 4 := by decide
theorem B6_strictMono : ∀ i j : Fin 32, i < j → lexLt (B6 i) (B6 j) := by decide

theorem B6_injective : Function.Injective B6 := by
  intro i j h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (lexLt_irrefl (B6 i) (h ▸ B6_strictMono i j hlt)).elim
  · rfl
  · exact (lexLt_irrefl (B6 j) (h.symm ▸ B6_strictMono j i hgt)).elim

theorem B12_deg : ∀ i : Fin 16, totalDeg (B12 i) = 12 := by decide
theorem B12_odd : ∀ i : Fin 16, yParity (B12 i) = 1 := by decide
theorem B12_le_four : ∀ (i : Fin 16) (k : Fin 4), B12 i k ≤ 4 := by decide
theorem B12_strictMono : ∀ i j : Fin 16, i < j → lexLt (B12 i) (B12 j) := by decide

theorem B12_injective : Function.Injective B12 := by
  intro i j h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (lexLt_irrefl (B12 i) (h ▸ B12_strictMono i j hlt)).elim
  · rfl
  · exact (lexLt_irrefl (B12 j) (h.symm ▸ B12_strictMono j i hgt)).elim

theorem E36_deg : ∀ m : Fin 36, totalDeg (E36 m) = 6 := by decide
theorem E36_even : ∀ m : Fin 36, yParity (E36 m) = 0 := by decide
theorem E36_le_four : ∀ (m : Fin 36) (k : Fin 4), E36 m k ≤ 4 := by decide

theorem E44_deg : ∀ e : Fin 44, totalDeg (E44 e) = 6 := by decide
theorem E44_even : ∀ e : Fin 44, yParity (E44 e) = 0 := by decide
theorem E44_strictMono : ∀ i j : Fin 44, i < j → lexLt (E44 i) (E44 j) := by decide

theorem E44_injective : Function.Injective E44 := by
  intro i j h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (lexLt_irrefl (E44 i) (h ▸ E44_strictMono i j hlt)).elim
  · rfl
  · exact (lexLt_irrefl (E44 j) (h.symm ▸ E44_strictMono j i hgt)).elim

theorem E44_tangentIdx : ∀ m : Fin 36, E44 (tangentIdx m) = E36 m := by decide
theorem tangentIdx_injective : Function.Injective tangentIdx := by decide

theorem labelTuple_le_four (s : Label) (k : Fin 4) : labelTuple s k ≤ 4 := by
  cases s with
  | inl i => exact B6_le_four i k
  | inr j => exact B12_le_four j k

theorem labelTuple_odd (s : Label) : yParity (labelTuple s) = 1 := by
  cases s with
  | inl i => exact B6_odd i
  | inr j => exact B12_odd j

theorem labelTuple_deg (s : Label) : totalDeg (labelTuple s) = 6 * labelPole s := by
  cases s with
  | inl i => exact B6_deg i
  | inr j => exact B12_deg j

theorem labelTuple_injective : Function.Injective labelTuple := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (B6_injective h)
  · have hd := congrArg totalDeg h
    simp [labelTuple, B6_deg, B12_deg] at hd
  · have hd := congrArg totalDeg h
    simp [labelTuple, B6_deg, B12_deg] at hd
  · exact congrArg Sum.inr (B12_injective h)

/-- Bipartite edge relation on `(B6, B12)` induced by addition of `E36 m`. -/
def exponentEdge (m : Fin 36) (i : Fin 32) (j : Fin 16) : Prop :=
  ∀ k : Fin 4, B6 i k + E36 m k = B12 j k

instance (m : Fin 36) (i : Fin 32) (j : Fin 16) : Decidable (exponentEdge m i j) := by
  unfold exponentEdge; infer_instance

/-- Target source `A = X0^3 Y0^3` is `B6 27`. -/
def targetAIdx : Fin 32 := 27

theorem B6_targetAIdx : B6 targetAIdx = ![3, 0, 3, 0] := by decide

/-- Embedding of core variables `(x0, x1, y0, y1)` into `(X0, X1, X2, Y0, Y1, Y2)`. -/
def coreEmbed : Fin 4 → Fin 6 := ![0, 1, 3, 4]

/-- Integer coordinates of the Fermat sextic `x0^6 + x1^6 + y0^6 + y1^6` in `E44`. -/
def fermatPoint : Fin 44 → ℤ := fun e =>
  if e.val = 0 ∨ e.val = 6 ∨ e.val = 15 ∨ e.val = 43 then 1 else 0

/-- Exact rational coordinates of `four-plus-two-residual`'s core `H` in `E44`. -/
def targetPointQ : Fin 44 → ℚ := fun e =>
  match e.val with
  | 0  => 1
  | 1  => 15 / 7
  | 5  => 5 / 7
  | 6  => 1
  | 15 => 1
  | 19 => 10 / 7
  | 24 => 10 / 7
  | 35 => 5 / 7
  | 42 => 5 / 7
  | 43 => 1
  | _  => 0

noncomputable section Polynomials

/-- Monomial `Z^a` in `MvPolynomial (Fin 4) R`. -/
def mon (R : Type*) [CommRing R] (a : Tuple) : MvPolynomial (Fin 4) R :=
  MvPolynomial.monomial (toExp a) 1

theorem mon_add (R : Type*) [CommRing R] (a b : Tuple) :
    mon R (fun i => a i + b i) = mon R a * mon R b := by
  simp only [mon, toExp_add, MvPolynomial.monomial_mul, one_mul]

theorem mon_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : Tuple) :
    MvPolynomial.map φ (mon R a) = mon S a := by
  simp only [mon, MvPolynomial.map_monomial, map_one]

/-- The 44-parameter universal `σ`-even degree-6 core polynomial. -/
def universalH (R : Type*) [CommRing R] : MvPolynomial (Fin 4) (MvPolynomial (Fin 44) R) :=
  ∑ e : Fin 44, MvPolynomial.monomial (toExp (E44 e)) (MvPolynomial.X e)

/-- The Fermat core polynomial `x0^6 + x1^6 + y0^6 + y1^6`. -/
def fermatH (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 + MvPolynomial.X 2 ^ 6 + MvPolynomial.X 3 ^ 6

theorem universalH_map_constants {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    MvPolynomial.map (MvPolynomial.map φ) (universalH R) = universalH S := by
  simp only [universalH, map_sum, MvPolynomial.map_monomial, MvPolynomial.map_X]

private theorem exp_fermat_0 : toExp (E44 43) = Finsupp.single (0 : Fin 4) 6 := by
  ext i; simp only [toExp_apply, Finsupp.single_apply]; fin_cases i <;> decide

private theorem exp_fermat_1 : toExp (E44 15) = Finsupp.single (1 : Fin 4) 6 := by
  ext i; simp only [toExp_apply, Finsupp.single_apply]; fin_cases i <;> decide

private theorem exp_fermat_2 : toExp (E44 6) = Finsupp.single (2 : Fin 4) 6 := by
  ext i; simp only [toExp_apply, Finsupp.single_apply]; fin_cases i <;> decide

private theorem exp_fermat_3 : toExp (E44 0) = Finsupp.single (3 : Fin 4) 6 := by
  ext i; simp only [toExp_apply, Finsupp.single_apply]; fin_cases i <;> decide

/-- Evaluating `universalH R` at `fermatPoint` yields `fermatH R` over any commutative ring `R`. -/
theorem map_universalH_fermat (R : Type*) [CommRing R] :
    MvPolynomial.map (MvPolynomial.eval (fun e : Fin 44 => (fermatPoint e : R))) (universalH R) =
      fermatH R := by
  simp only [universalH, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_X]
  let S : Finset (Fin 44) := {0, 6, 15, 43}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have h06 : (0 : Fin 44) ≠ 6 := by decide
    have h015 : (0 : Fin 44) ≠ 15 := by decide
    have h043 : (0 : Fin 44) ≠ 43 := by decide
    have h615 : (6 : Fin 44) ≠ 15 := by decide
    have h643 : (6 : Fin 44) ≠ 43 := by decide
    have h1543 : (15 : Fin 44) ≠ 43 := by decide
    have hf0 : fermatPoint 0 = 1 := by decide
    have hf6 : fermatPoint 6 = 1 := by decide
    have hf15 : fermatPoint 15 = 1 := by decide
    have hf43 : fermatPoint 43 = 1 := by decide
    dsimp only [S]
    rw [Finset.sum_insert (by simp [h06, h015, h043]),
        Finset.sum_insert (by simp [h615, h643]),
        Finset.sum_insert (by simp [h1543]),
        Finset.sum_singleton,
        hf0, hf6, hf15, hf43, exp_fermat_0, exp_fermat_1, exp_fermat_2, exp_fermat_3]
    simp only [Int.cast_one, fermatH, MvPolynomial.X_pow_eq_monomial]
    ring
  · intro e _ he
    have hne : fermatPoint e = 0 := by
      unfold fermatPoint
      rw [if_neg]
      intro h
      apply he
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases h with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rw [hne, Int.cast_zero, map_zero]

/-- The target core polynomial `H_fpt` over `ℚ`. -/
def targetHQ : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.map (MvPolynomial.eval targetPointQ) (universalH ℚ)

end Polynomials

end FptMonomials


