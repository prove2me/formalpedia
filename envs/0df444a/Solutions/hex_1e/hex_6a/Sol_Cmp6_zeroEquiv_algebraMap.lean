-- Prove2me | solution 1 for Cmp6.zeroEquiv_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:04:01.013109+00:00
-- url     : https://prove2.me/submissions/cada0ad0-8def-4b5d-9c07-2844c24bde97

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (a : Reformulated.AutPerF.Ainf l (NC l)) :
    zeroEquiv l (algebraMap _ (Reformulated.AutPerF.AcrisZero l (NC l)) a) =
      algebraMap (AInf ℂ_[l] l) (ACris.ACrisZero ℂ_[l] l) a := rfl
end Cmp6
