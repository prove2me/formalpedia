-- Prove2me | solution 1 for PositivityTheory.LocInh.aB_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:10:16.60899+00:00
-- url     : https://prove2.me/submissions/eb391338-6526-45ef-9767-862d2516bd02

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_9f.hex_2d.Thm_P2M_PositivityTheory_LocInh__CD_aB_4824311965f2
import Theorems.hex_f5.hex_3d.Thm_PositivityTheory_LocInh_wittTo_injective
import Theorems.hex_87.hex_56.Thm_PositivityTheory_LocInh_ainfMap_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution : Function.Injective (Per6.aB l) := by
  intro a b h
  have h1 := congrArg (ιCD l) h
  rw [ιCD_aB, ιCD_aB] at h1
  exact ainfMap_injective (wittTo_injective
    (IsPerfectoidField.algebraMap_bDeRham_injective (K := ℂ_[l]) (p := l) h1))
end PositivityTheory.LocInh
