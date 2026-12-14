-- Prove2me | solution 1 for QCloneFan.no_cloning_inner_product
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:36.105763+00:00
-- url     : https://prove2.me/submissions/77ac34c9-df8f-479e-a808-f6e2b37deb33

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

open QCloneFan Matrix
open scoped ComplexConjugate ComplexOrder

theorem solution {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix (H × H) (H × H) ℂ) (hU : U ∈ Matrix.unitaryGroup (H × H) ℂ)
    (s ϕ ψ : H → ℂ) (hs : IsUnitVec s) (hϕ : IsUnitVec ϕ) (hψ : IsUnitVec ψ)
    (hUϕ : U *ᵥ tens ϕ s = tens ϕ ϕ) (hUψ : U *ᵥ tens ψ s = tens ψ ψ) :
    braket ψ ϕ = braket ψ ϕ ^ 2 ∧ (braket ψ ϕ = 0 ∨ (braket ψ ϕ = 1 ∧ ψ = ϕ)) := by
  have hnorm (v : H → ℂ) (hv : IsUnitVec v) : braket v v = 1 := by
    calc
      braket v v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [braket, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
      _ = 1 := by rw [show ∑ i, ‖v i‖ ^ 2 = 1 from hv, Complex.ofReal_one]
  have htens (a b c d : H → ℂ) :
      braket (tens a b) (tens c d) = braket a c * braket b d := by
    simp_rw [braket, tens, Fintype.sum_prod_type, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have hpres (x y : H × H → ℂ) : braket (U *ᵥ x) (U *ᵥ y) = braket x y := by
    have hu : Uᴴ * U = 1 := hU.1
    change star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hu, vecMul_one]
  have heq : braket ψ ϕ = braket ψ ϕ ^ 2 := by
    calc
      braket ψ ϕ = braket (tens ψ s) (tens ϕ s) := by rw [htens, hnorm s hs, mul_one]
      _ = braket (tens ψ ψ) (tens ϕ ϕ) := by rw [← hUψ, ← hUϕ, hpres]
      _ = braket ψ ϕ ^ 2 := by rw [htens, sq]
  refine ⟨heq, or_iff_not_imp_left.mpr fun hne => ?_⟩
  have hone : braket ψ ϕ = 1 := (mul_eq_left₀ hne).mp (by rw [← sq, ← heq])
  refine ⟨hone, sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp ?_)⟩
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, star_dotProduct ϕ ψ]
  have hdot (x y : H → ℂ) : star x ⬝ᵥ y = braket x y := rfl
  simp only [hdot, hnorm ψ hψ, hnorm ϕ hϕ, hone, star_one, sub_self]
