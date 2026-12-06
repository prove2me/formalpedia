-- Prove2me | solution 1 for Cmp6.acrisNHom_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:52.963714+00:00
-- url     : https://prove2.me/submissions/318a4fef-900b-4c0e-9a22-37e944990af1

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
theorem _root_.solution (y : Reformulated.AutPerF.AcrisZero l (NC l)) :
    acrisNHom l (algebraMap _ (Reformulated.AutPerF.Acris l (NC l)) y) =
      algebraMap (ACris.ACrisZero ℂ_[l] l) (ACris.ACris ℂ_[l] l) (zeroEquiv l y) :=
  Reformulated.AutPerF.adicMap_algebraMap _ _ _ _ y
end Cmp6
