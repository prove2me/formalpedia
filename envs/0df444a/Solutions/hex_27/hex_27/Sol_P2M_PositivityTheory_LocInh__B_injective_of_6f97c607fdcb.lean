-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B_injective_of_6f97c607fdcb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:41.279929+00:00
-- url     : https://prove2.me/submissions/4b72f83a-404b-4e78-bc04-1209db5b5e6a

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Theorems.hex_a7.hex_b6.Thm_PositivityTheory_LocInh_IsFrac_frob_injective
import Theorems.hex_7d.hex_13.Thm_PositivityTheory_LocInh_frob_cB_injective
import Theorems.hex_69.hex_57.Thm_P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a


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
theorem _root_.solution (h : Function.Injective (ACris.phi ℂ_[l] l)) :
    Function.Injective (Per6.φB l) :=
  (cB_isFrac l).frob_injective frob_cB_injective φB_cB h
end PositivityTheory.LocInh
