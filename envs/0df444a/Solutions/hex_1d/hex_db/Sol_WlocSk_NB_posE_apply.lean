-- Prove2me | solution 1 for WlocSk.NB.posE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:57:56.260222+00:00
-- url     : https://prove2.me/submissions/a7886e31-b978-40c9-a81e-69100fc1d589

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution (p : Ix k r) : posE k r p = pos k r p := rfl
end WlocSk.NB
