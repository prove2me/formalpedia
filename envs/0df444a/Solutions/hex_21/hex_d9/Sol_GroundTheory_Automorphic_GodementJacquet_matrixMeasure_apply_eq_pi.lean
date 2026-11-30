-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.matrixMeasure_apply_eq_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:11:35.838885+00:00
-- url     : https://prove2.me/submissions/4e1f98f7-94b6-4243-b933-35ddad1bb082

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
    {X : Set (Matrix (Fin m) (Fin m) F)} (hX : MeasurableSet X) :
    matrixMeasure (n := Fin m) μ₁ X =
      (Measure.pi fun _ : Fin m × Fin m => μ₁) (Measures.entries F m '' X) := by
  have hmp := measurePreserving_matrixCoord (n := Fin m) μ₁
  have hinj : Function.Injective (matrixCoord : Matrix (Fin m) (Fin m) F → Fin m × Fin m → F) :=
    (Measures.entries F m).injective
  have himg : MeasurableSet ((matrixCoord : Matrix (Fin m) (Fin m) F → Fin m × Fin m → F) '' X) :=
    (Measures.entriesHomeomorph F m).measurableEmbedding.measurableSet_image.2 hX
  change _ = (Measure.pi fun _ : Fin m × Fin m => μ₁)
    ((matrixCoord : Matrix (Fin m) (Fin m) F → Fin m × Fin m → F) '' X)
  rw [← hmp.measure_preimage himg.nullMeasurableSet, Set.preimage_image_eq _ hinj]
end GroundTheory.Automorphic.GodementJacquet
