-- Prove2me | Definitions.hex_ce.hex_13.Def_HodgeComputerDiagonalPermutationPremGlue
-- name    : HodgeComputerDiagonalPermutationPremGlue
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-08T13:57:30.223795+00:00
-- url     : https://prove2.me/theorems/ce13ca47-6e5b-5567-b3dd-4b4afe61bb78
-- title:
--   Diagonal-permutation Farkas functional: the PremGlue namespace (peel, prem0, div0, Phi)
-- statement:
--   The PremGlue namespace for the DiagonalPermutation Hodge certificate: peel views a polynomial in six variables as a polynomial in X 0 over polynomials in the other five variables; prem0 and div0 are the remainder and quotient modulo the sextic F in the variable X 0; Phi is the Farkas functional, the coefficient of X1^6 X3^3 in the X0^3 part of the remainder. The downstream Phi theorems (one per basis vanishing, PremGlue.Phi Lexpr = 0) are stated against these definitions; the supporting lemmas and the Phi_exhibit workhorse are inlined into each Phi proof file.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the 105 basis vanishings

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false
noncomputable section

open MvPolynomial Polynomial
open HodgeComputer HodgeComputer.DiagonalPermutation

-- The ambient dimension of the diagonal permutation instance is the literal `5`
-- (same device as the accepted Route A / bypass sketches).
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.DiagonalPermutation.n

namespace PremGlue

/-- Peel off variable `0`: view a polynomial in six variables as a polynomial
in `X 0` over polynomials in the other five variables. At Mathlib rev
0df444a, `MvPolynomial.finSuccEquiv` already peels index `0`
(`finSuccEquiv_X_zero`, `finSuccEquiv_X_succ`), so no rename transport is
needed. -/
abbrev peel : MvPolynomial (Fin 6) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 5) ℂ) :=
  MvPolynomial.finSuccEquiv ℂ 5

/-- Remainder of `p` modulo `F` in the variable `X 0`, transported back to
`MvPolynomial (Fin 6) ℂ`. -/
def prem0 (p : MvPolynomial (Fin 6) ℂ) : MvPolynomial (Fin 6) ℂ :=
  peel.symm (peel p %ₘ peel F)

/-- Quotient of `p` modulo `F` in the variable `X 0`, transported back. -/
def div0 (p : MvPolynomial (Fin 6) ℂ) : MvPolynomial (Fin 6) ℂ :=
  peel.symm (peel p /ₘ peel F)

/-- The numeral `5` as a constant polynomial is homogeneous of degree `0`. -/
private lemma hom_five : (5 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 := by
  have h1 : (1 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_one (σ := Fin 6) (R := ℂ)
  rw [show (5 : MvPolynomial (Fin 6) ℂ) = 1 + 1 + 1 + 1 + 1 by norm_num]
  exact ((((h1.add h1).add h1).add h1).add h1)

/-- Every monomial of the instance sextic `F` has degree `6`
    (term-mode proof generated from the definition's expression tree). -/
lemma hom_F : HodgeComputer.DiagonalPermutation.F.IsHomogeneous 6 :=
  ((((((((((((((((((((((((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 6).add (((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ)))).add (((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ)))).add (((((hom_five.mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ)))).add (((((hom_five.mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ)))).add (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 6)).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ)))).add (((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ)))).add (((((hom_five.mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6))).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ)))).add (MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 6)).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6))).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ)))).add ((((hom_five.mul (MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 2)).mul (MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6))).mul (MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 3)).mul (MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ)))).add (MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 6)).add (MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 6)).add (MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 6))

/-- Specialization of the last five variables to `0`, as a map into
univariate polynomials over `MvPolynomial (Fin 5) ℂ` (only the `X 0`
direction survives). -/
abbrev spec0 : MvPolynomial (Fin 6) ℂ →+* Polynomial (MvPolynomial (Fin 5) ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 5) ℂ))
    (fun i : Fin 6 => if i = 0 then (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      else 0)

/-- The coefficient of `X 0 ^ k` in `p` is the constant coefficient of the
`X ^ k` coefficient of `spec0 p`. Proved by induction on `p`, with `k`
universally quantified so the `mul_X` case can step down. -/
lemma coeff_cons (p : MvPolynomial (Fin 6) ℂ) : ∀ k : ℕ,
    MvPolynomial.coeff (Finsupp.cons k 0) p =
      MvPolynomial.coeff 0 (Polynomial.coeff (spec0 p) k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [Finsupp.cons_zero_zero, MvPolynomial.coeff_C]
    · have hne : (0 : Fin 6 →₀ ℕ) ≠ Finsupp.cons k 0 := by
        intro h
        have h0 := congrArg (fun s : Fin 6 →₀ ℕ => s 0) h
        simp only [Finsupp.zero_apply, Finsupp.cons_zero] at h0
        exact hk h0.symm
      simp [MvPolynomial.coeff_C, hne, Polynomial.coeff_C, hk]
  | add p q hp hq =>
    intro k
    simp [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp k, hq k]
  | mul_X p i hp =>
    intro k
    by_cases hi : i = 0
    · subst hi
      have hspec : spec0 (p * MvPolynomial.X (0 : Fin 6)) =
          spec0 p * Polynomial.X := by
        rw [map_mul]
        congr 1
        simp [spec0]
      by_cases hk : k = 0
      · subst hk
        rw [hspec, Finsupp.cons_zero_zero]
        have hL : MvPolynomial.coeff (0 : Fin 6 →₀ ℕ)
            (p * MvPolynomial.X (0 : Fin 6)) = 0 := by
          show MvPolynomial.constantCoeff (p * MvPolynomial.X (0 : Fin 6)) = 0
          rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero]
        rw [hL]
        simp
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hcons : Finsupp.cons (k' + 1) (0 : Fin 5 →₀ ℕ) =
            Finsupp.cons k' 0 + Finsupp.single (0 : Fin 6) 1 := by
          rw [Finsupp.cons_zero_eq_single_zero, Finsupp.cons_zero_eq_single_zero,
            ← Finsupp.single_add]
        rw [hcons, MvPolynomial.coeff_mul_X, hspec, Polynomial.coeff_mul_X]
        exact hp k'
    · have hXi : spec0 (MvPolynomial.X i) = 0 := by
        simp [spec0, hi]
      have hspec0 : spec0 (p * MvPolynomial.X i) = 0 := by
        rw [map_mul, hXi, mul_zero]
      rw [hspec0]
      simp only [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
      obtain ⟨j, rfl⟩ : ∃ j : Fin 5, i = j.succ := by
        rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
        · exact absurd h hi
        · exact ⟨j, rfl⟩
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have hxi : x.2 (Fin.succ j) = 0 := by
        have h := congrArg (fun s : Fin 6 →₀ ℕ => s (Fin.succ j)) hx
        simp only [Finsupp.add_apply, Finsupp.cons_succ, Finsupp.zero_apply] at h
        omega
      have hne : Finsupp.single (Fin.succ j) 1 ≠ x.2 := by
        intro h
        have h2 := congrArg (fun s : Fin 6 →₀ ℕ => s (Fin.succ j)) h
        simp only [Finsupp.single_eq_same] at h2
        omega
      rw [MvPolynomial.coeff_X, if_neg hne, mul_zero]

/-- Specializing `F` at `(X, 0, 0, 0, 0, 0)` leaves `X ^ 6`. -/
lemma evalF : spec0 HodgeComputer.DiagonalPermutation.F = Polynomial.X ^ 6 := by
  simp [HodgeComputer.DiagonalPermutation.F, spec0, MvPolynomial.coe_eval₂Hom]

/-- The tail exponent of the target monomial `X0^3 X1^6 X3^3`, in `Fin 5`
coordinates (variables `1` and `3` become `0` and `2`). -/
def m0 : Fin 5 →₀ ℕ := Finsupp.single 0 6 + Finsupp.single 2 3

/-- The Farkas functional of the pilot: the coefficient of `X1^6 X3^3` in
the `X0^3` part of `prem_X0`. -/
def Phi (p : MvPolynomial (Fin 6) ℂ) : ℂ :=
  MvPolynomial.coeff m0
    (Polynomial.coeff (peel p %ₘ peel HodgeComputer.DiagonalPermutation.F) 3)

end PremGlue


