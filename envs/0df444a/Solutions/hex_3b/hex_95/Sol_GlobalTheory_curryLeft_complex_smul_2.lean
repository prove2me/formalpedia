-- Prove2me | solution 2 for GlobalTheory.curryLeft_complex_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:02:45.029242+00:00
-- url     : https://prove2.me/submissions/a1bd4bb0-5337-4c3c-937e-b5f56a54a3fa

import Mathlib
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
theorem solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (c : ℂ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℂ) :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ (c • f)
      = c • continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ f := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
