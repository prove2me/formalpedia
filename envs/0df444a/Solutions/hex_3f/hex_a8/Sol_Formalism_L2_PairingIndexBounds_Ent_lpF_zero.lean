-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.lpF_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:25:56.386258+00:00
-- url     : https://prove2.me/submissions/78c0af02-5f8f-499d-bdbe-9e12a02fae88

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution : lpF R n 0 = 1 := by
  unfold lpF lpMinor
  rw [dif_pos (Nat.zero_le n), Matrix.det_isEmpty]
end Formalism.L2.PairingIndexBounds.Ent
