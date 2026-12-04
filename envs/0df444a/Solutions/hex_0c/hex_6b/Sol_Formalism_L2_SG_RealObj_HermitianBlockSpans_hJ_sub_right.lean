-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.HermitianBlockSpans.hJ_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:45:31.81446+00:00
-- url     : https://prove2.me/submissions/95ac99f8-d95b-4ced-bca3-7fd65db3ba1d

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.HermitianBlockSpans
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.HermitianBlockSpans
theorem _root_.solution (x y w : Fin n → ℂ) : hJ ε w (x - y) = hJ ε w x - hJ ε w y := by
  unfold hJ; rw [Matrix.mulVec_sub, dotProduct_sub]
end Formalism.L2.SG.RealObj.HermitianBlockSpans
