-- Prove2me | solution 1 for GlobalTheory.GradedLogDeriv.jacobi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:35:21.865749+00:00
-- url     : https://prove2.me/submissions/064fd867-fc2e-40db-9dea-b32ed3dd59dd

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugateStatement
import Definitions.hex_56.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecompositionStatement
import Definitions.hex_05.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBoundStatement
import Definitions.hex_e8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBoundStatement
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBoundStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMetricDerivativeBound
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_19.hex_c5.Thm_GlobalTheory_T_fderiv_det_eq_trace_adjugate
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedLogDeriv
namespace GlobalTheory.GradedLogDeriv
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (B : E → Matrix (Fin n) (Fin n) ℂ) (w : E)
    (hB : ∀ a b, DifferentiableAt ℝ (fun w' => B w' a b) w) :
    DifferentiableAt ℝ (fun w' => (B w').det) w ∧
      ∀ ξ : E, fderiv ℝ (fun w' => (B w').det) w ξ = ((B w).adjugate * dMat B w ξ).trace  :=
  GlobalTheory.T.fderiv_det_eq_trace_adjugate B w hB
end GlobalTheory.GradedLogDeriv
