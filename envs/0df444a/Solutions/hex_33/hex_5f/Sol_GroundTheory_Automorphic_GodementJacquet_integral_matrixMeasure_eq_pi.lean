-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_matrixMeasure_eq_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:09:45.042842+00:00
-- url     : https://prove2.me/submissions/3e3f3987-e597-49ec-a40a-961cbf5bbff5

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Theorems.hex_42.hex_d8.Thm_GroundTheory_Automorphic_GJMatrix_measurePreserving_matrixCoord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ₁ : Measure F) [μ₁.IsAddHaarMeasure]
    (f : Matrix (Fin m) (Fin m) F → ℂ) :
    ∫ X, f X ∂matrixMeasure (n := Fin m) μ₁ =
      ∫ x, f ((Measures.entries F m).symm x) ∂(Measure.pi fun _ : Fin m × Fin m => μ₁) := by
  have hmp := measurePreserving_matrixCoord (n := Fin m) μ₁
  rw [← hmp.integral_comp (Measures.entriesHomeomorph F m).measurableEmbedding]
  rfl
end GroundTheory.Automorphic.GodementJacquet
