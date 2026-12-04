-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.norm_two_zp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:18.262824+00:00
-- url     : https://prove2.me/submissions/270ce0b4-4c99-4179-9b1a-3f49f47682a4

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_3d.hex_ec.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp
import Theorems.hex_38.hex_72.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp_eq_one
import Theorems.hex_95.hex_bb.Thm_Formalism_MainNotions_Ext_CutA_not_dvd_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (hp : p ≠ 2) : ‖(2 : ℤ_[p])‖ = 1 := by
  have h := norm_int_cp_eq_one (p := p) 2 (not_dvd_two hp)
  rw [norm_int_cp] at h
  exact_mod_cast h
end Formalism.MainNotions.Ext.CutA
