-- Prove2me | solution 3 for GroundTheory.Automorphic.ArchWhittaker.mem_weightSpace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:19.915532+00:00
-- url     : https://prove2.me/submissions/349b89b8-a7ad-4ee6-8034-7dbdcffd0c4e

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
theorem solution {j : ℤ} {v : H} :
    v ∈ weightSpace σ j ↔ ∀ θ : ℝ, σ (kMat θ) v = chi j θ • v := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
