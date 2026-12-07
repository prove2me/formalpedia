-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B_tB_dcca260501a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:40.058783+00:00
-- url     : https://prove2.me/submissions/7130484c-cf8d-4a1c-9b43-1383bab90c9e

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Theorems.hex_ef.hex_e9.Thm_PositivityTheory_LocInh_frob_map_mul_natCast
import Theorems.hex_df.hex_d8.Thm_PositivityTheory_LocInh_frob_phi_tA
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
theorem _root_.solution : Per6.φB l (tB l) = (l : Per6.Bcris l) * tB l :=
  ((φB_cB (Per6.tA l)).trans (congrArg (Per6.cB l) frob_phi_tA)).trans
    (frob_map_mul_natCast (Per6.cB l) l (Per6.tA l))
end PositivityTheory.LocInh
