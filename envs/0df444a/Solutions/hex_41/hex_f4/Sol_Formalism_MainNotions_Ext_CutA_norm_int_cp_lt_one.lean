-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.norm_int_cp_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:06:18.326584+00:00
-- url     : https://prove2.me/submissions/ecc803bb-c400-4ec2-a6a0-60f269baa2d3

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_3d.hex_ec.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp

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
theorem _root_.solution (n : ℤ) (h : (p : ℤ) ∣ n) : ‖(n : ℂ_[p])‖ < 1 := by
  rw [norm_int_cp]
  exact (PadicInt.norm_int_lt_one_iff_dvd n).mpr h
end Formalism.MainNotions.Ext.CutA
