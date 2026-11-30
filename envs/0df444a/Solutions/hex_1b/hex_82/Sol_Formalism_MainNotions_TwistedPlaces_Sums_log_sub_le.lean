-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.log_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:59.29931+00:00
-- url     : https://prove2.me/submissions/48617729-4783-437b-9d17-d0dbe254fc97

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Real.log v - Real.log u ≤ (v - u) / u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h
  have : v / u - 1 = (v - u) / u := by field_simp
  linarith
end Formalism.MainNotions.TwistedPlaces.Sums
