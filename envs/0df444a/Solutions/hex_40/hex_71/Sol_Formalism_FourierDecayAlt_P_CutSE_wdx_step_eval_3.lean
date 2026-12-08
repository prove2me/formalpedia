-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutSE.wdx_step_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:24:06.48596+00:00
-- url     : https://prove2.me/submissions/8bac894b-29cd-485d-a8c8-630add1b9715

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_80.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWdExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
theorem solution {m : ℕ} {f : ℂ → ℂ} {t : ℂ} (h : ℂ) (w : Fin m → ℂ) :
    (fderiv ℝ (iteratedFDeriv ℝ m f) t h) w = iteratedFDeriv ℝ (m + 1) f t (Fin.cons h w) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fderiv; try unfold iteratedFDeriv; try unfold Fin.cons; first | rfl | omega | ring | norm_num | simp_all | grind)
