-- Prove2me | solution 1 for GlobalTheory.T.fderiv_det_eq_trace_adjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:23:16.664857+00:00
-- url     : https://prove2.me/submissions/181600cf-c7ad-44b8-9f39-2283c029227a

import Mathlib
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugateStatement
import Theorems.hex_e7.hex_2f.Thm_GlobalTheory_MatDeriv_jacobi_fderiv_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (B : E → Matrix (Fin n) (Fin n) ℂ) (w : E), (∀ a b, DifferentiableAt ℝ (fun w' => B w' a b) w) → DifferentiableAt ℝ (fun w' => (B w').det) w ∧ ∀ ξ : E, fderiv ℝ (fun w' => (B w').det) w ξ = ((B w).adjugate * dMat B w ξ).trace := by
  first | exact @GlobalTheory.MatDeriv.jacobi_fderiv_det | exact GlobalTheory.MatDeriv.jacobi_fderiv_det | (intros; apply GlobalTheory.MatDeriv.jacobi_fderiv_det <;> assumption)
end _root_.GlobalTheory.T
