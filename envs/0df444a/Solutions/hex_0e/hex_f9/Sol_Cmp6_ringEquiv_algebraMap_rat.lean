-- Prove2me | solution 1 for Cmp6.ringEquiv_algebraMap_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:10:02.090687+00:00
-- url     : https://prove2.me/submissions/7224c690-a25b-451e-9e2a-26d213d905cb

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore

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
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (c : A ≃+* B) (q : ℚ) : c (algebraMap ℚ A q) = algebraMap ℚ B q :=
  RingHom.congr_fun (RingHom.ext_rat (c.toRingHom.comp (algebraMap ℚ A)) (algebraMap ℚ B)) q
end Cmp6
