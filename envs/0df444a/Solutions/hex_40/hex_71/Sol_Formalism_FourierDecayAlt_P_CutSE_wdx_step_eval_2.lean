-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.wdx_step_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:12:21.005489+00:00
-- url     : https://prove2.me/submissions/1f9b14fa-ec2f-47b6-9c85-e60e50d350ff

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
