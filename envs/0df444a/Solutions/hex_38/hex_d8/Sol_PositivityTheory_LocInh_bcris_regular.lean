-- Prove2me | solution 1 for PositivityTheory.LocInh.bcris_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:30:29.593601+00:00
-- url     : https://prove2.me/submissions/1cf2037f-3513-4bc5-887c-fcf925b5dd81

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Theorems.hex_81.hex_01.Thm_PositivityTheory_LocInh_reg_core
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_ec.hex_39.Thm_PositivityTheory_LocInh_inv_exists_plus
import Theorems.hex_02.hex_70.Thm_PositivityTheory_LocInh_isUnit_tB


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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1600000
namespace PositivityTheory.LocInh
theorem _root_.solution (K : FinExt l) {b : Per6.Bcris l} (hb0 : b ≠ 0)
    (hb : ∀ g ∈ GK K, ∃ q : ℚ_[l], Per6.σB g b = qB l q * b) : IsUnit b := by
  obtain ⟨n, y, h⟩ := inv_exists_plus b
  exact reg_core untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one K isUnit_tB
    ((cD_apply (Per6.tA l)).symm.trans (ιCD_cB (Per6.tA l)).symm) hb0 hb h
end PositivityTheory.LocInh
