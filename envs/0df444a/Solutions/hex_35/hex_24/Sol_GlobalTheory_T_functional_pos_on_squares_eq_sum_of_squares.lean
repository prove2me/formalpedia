-- Prove2me | solution 1 for GlobalTheory.T.functional_pos_on_squares_eq_sum_of_squares
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:23:31.537749+00:00
-- url     : https://prove2.me/submissions/e7046195-39bb-4a5a-b0fc-dd874bbd5ba2

import Mathlib
import Definitions.hex_2f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionalPosOnSquaresEqSumOfSquares
import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_7a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionalPosOnSquaresEqSumOfSquaresStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_da.hex_25.Thm_GlobalTheory_Poinc_SumSqFunctional_sumsq_functional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (lam : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), (∀ l : X →ₗ[ℤ] ℤ, l ≠ 0 → 0 < lam (GlobalTheory.PolFan.sqForm l)) → ∃ (D m : ℕ) (a : Fin m → X), 1 ≤ D ∧ Submodule.span ℤ (Set.range a) = ⊤ ∧ ∀ β : LinearMap.BilinForm ℤ X, (∀ x y, β x y = β y x) → ∑ i, β (a i) (a i) = (D : ℤ) * lam β := by
  first | exact @GlobalTheory.Poinc.SumSqFunctional.sumsq_functional | exact GlobalTheory.Poinc.SumSqFunctional.sumsq_functional | (intros; apply GlobalTheory.Poinc.SumSqFunctional.sumsq_functional <;> assumption)
end _root_.GlobalTheory.T
