-- Prove2me | solution 1 for GlobalTheory.curryLeft_complex_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:37:07.865051+00:00
-- url     : https://prove2.me/submissions/988d39fa-df90-4625-8d32-373512105835

import Mathlib
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (c : ℂ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℂ) :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ (c • f)
      = c • continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ f := by
  ext v m
  simp
end GlobalTheory
