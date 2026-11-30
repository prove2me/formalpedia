-- Prove2me | solution 1 for Spinor.topExteriorCoeff_contractionAction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:38.432787+00:00
-- url     : https://prove2.me/submissions/74f66739-8454-470d-b032-0dc9cf7b8193

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_85.hex_af.Thm_ExteriorAlgebra_topExteriorCoeff_eq_zero_of_mem_exteriorPower_ne
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (W : Submodule K V)
    [FiniteDimensional K W] (d : Module.Dual K W) (x : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
      (contractionAction (K := K) W d x) = 0 := by
  let b := Module.finBasis K W
  let F : IsotropicExteriorModel (K := K) W →ₗ[K] K :=
    (ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)).comp
      (contractionAction (K := K) W d)
  have hF : F = 0 := by
    refine b.ExteriorAlgebra.ext fun s => ?_
    change ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
        (contractionAction (K := K) W d (b.ExteriorAlgebra s)) = 0
    by_cases hs0 : s.card = 0
    · have hs : s = ∅ := Finset.card_eq_zero.mp hs0
      subst hs
      have hzero :
          contractionAction (K := K) W d (1 : IsotropicExteriorModel (K := K) W) = 0 := by
        simpa using contractionAction_algebraMap (K := K) (W := W) (d := d) (r := 1)
      rw [basis_empty, hzero]
      simp
    · have hbasis_mem : b.ExteriorAlgebra s ∈ ⋀[K]^s.card W := by
        have hbasis_eq :
            b.ExteriorAlgebra s =
              ((b.exteriorPower s.card)
                (Set.powersetCard.ofCard (s := s) rfl) :
                ExteriorAlgebra K W) := by
          exact ExteriorAlgebra.basis_eq_coe_basis
            (R := K) (m := s.card) (b := b)
            (s := Set.powersetCard.ofCard (s := s) rfl)
        rw [hbasis_eq]
        exact ((b.exteriorPower s.card)
          (Set.powersetCard.ofCard (s := s) rfl)).2
      have hpred :
          contractionAction (K := K) W d (b.ExteriorAlgebra s) ∈ ⋀[K]^(s.card - 1) W :=
        contractionAction_mem_exteriorPower_pred (K := K) (W := W) d
          ⟨b.ExteriorAlgebra s, hbasis_mem⟩
      have hdeg : s.card - 1 ≠ Module.finrank K W := by
        have hle : s.card ≤ Module.finrank K W := by
          simpa using Finset.card_le_univ s
        have hpos : 0 < s.card := Nat.pos_of_ne_zero hs0
        omega
      exact ExteriorAlgebra.topExteriorCoeff_eq_zero_of_mem_exteriorPower_ne
        (K := K) (M := W) hdeg hpred
  simpa [F] using congrArg (fun f : IsotropicExteriorModel (K := K) W →ₗ[K] K => f x) hF
end Spinor
