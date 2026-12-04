-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppIdx.wI_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:09:23.962743+00:00
-- url     : https://prove2.me/submissions/4439b8dd-0b5c-4f2a-9724-06b81224b8b4

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppIdx
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsKpp
variable {s kk r : ℕ}
namespace Formalism.L2.SG.Pf.KppIdx
theorem _root_.solution (hr : r = kk + 2 * s + 1) (i : Fin kk) : (wI hr i).1 = s + i.1 := rfl
end Formalism.L2.SG.Pf.KppIdx
