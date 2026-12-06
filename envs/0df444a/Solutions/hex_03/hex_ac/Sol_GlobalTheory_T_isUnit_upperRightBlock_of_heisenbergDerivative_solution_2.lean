-- Prove2me | solution 2 for GlobalTheory.T.isUnit_upperRightBlock_of_heisenbergDerivative_solution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:26.660095+00:00
-- url     : https://prove2.me/submissions/6977e66d-8e5a-403b-b78a-fea1db4242e8

import Mathlib
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolut
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_9b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolutStatement
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_FockFamily_isUnit_blockB_of_solution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ q, (∀ x, β x q = 0) → q = 0) →
    ∀ (J : (V × V) →ₗ[ℝ] (V × V)) (g : V → ℂ), Continuous g → g ≠ 0 →
    (∀ w x, GlobalTheory.GaussLine.dHeis β (J w) g x = Complex.I * GlobalTheory.GaussLine.dHeis β w g x) →
    IsUnit (GlobalTheory.FockFamily.blockB J) := by
  first | exact @GlobalTheory.FockFamily.isUnit_blockB_of_solution | exact GlobalTheory.FockFamily.isUnit_blockB_of_solution | (intros; apply GlobalTheory.FockFamily.isUnit_blockB_of_solution <;> assumption)
end _root_.GlobalTheory.T
