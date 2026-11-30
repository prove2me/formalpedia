-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.frame_exps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:30:10.273044+00:00
-- url     : https://prove2.me/submissions/13314d66-6d12-4b69-b512-c24607096f1e

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution {Cf : ℝ} (hCf : 2 ≤ Cf) {c : ℕ} (hc : 2 * c ≤ r * (r + 1)) :
    ((4 * (r + 1) : ℕ) : ℝ) ≤ Cf * ((2 * r + 2 : ℕ) : ℝ) ∧
    ((2 * r * (r + 1) + 2 * c : ℕ) : ℝ) ≤ Cf * ((2 * r + 2 : ℕ) : ℝ) ^ 2 := by
  have hc' : ((2 * c : ℕ) : ℝ) ≤ ((r * (r + 1) : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hc' ⊢
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor
  · nlinarith
  · have h8 : (0 : ℝ) ≤ (2 * r + 2) ^ 2 := by positivity
    nlinarith
end Formalism.MainNotions.FrameBoundFromBesselTorus
