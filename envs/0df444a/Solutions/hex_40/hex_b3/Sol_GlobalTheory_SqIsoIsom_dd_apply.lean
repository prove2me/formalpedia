-- Prove2me | solution 1 for GlobalTheory.SqIsoIsom.dd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:31:10.070289+00:00
-- url     : https://prove2.me/submissions/403bfcb6-be44-4cda-898a-8346b2425003

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.SqIsoIsom
theorem _root_.solution {s : Set (Pt E g)} {u : Pt E g → ℝ} (hu : ContDiffOn ℝ 2 u s) (hs : IsOpen s)
    {P : Pt E g} (hP : P ∈ s) (x : Pt E g) : DifferentiableAt ℝ (fun Q => fderiv ℝ u Q x) P := by
  have hd : DifferentiableOn ℝ (fderiv ℝ u) s :=
    (hu.fderiv_of_isOpen hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
  exact ((hd P hP).differentiableAt (hs.mem_nhds hP)).clm_apply (differentiableAt_const x)
end GlobalTheory.SqIsoIsom
