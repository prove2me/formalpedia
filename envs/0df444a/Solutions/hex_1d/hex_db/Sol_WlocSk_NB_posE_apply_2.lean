-- Prove2me | solution 2 for WlocSk.NB.posE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:26.709919+00:00
-- url     : https://prove2.me/submissions/2475169b-b06f-41c0-a069-b3466f4610cc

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
theorem solution (p : Ix k r) : posE k r p = pos k r p := by 
  rfl
