-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.index_scalar_multiple_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:21:49.181129+00:00
-- url     : https://prove2.me/submissions/21aa7322-25f2-41b5-a5a3-e6e5f0c6e457

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (s : Scale) (h : s.x ^ 14 ≤ s.X') : s.x ≤ s.X' ∧ 4 * Real.log s.x ≤ s.L := by
  have hx1 : 1 < s.x := s.one_lt_alt
  have hx0 : 0 < s.x := by linarith
  have hlog : 0 < Real.log s.x := Real.log_pos hx1
  have h14 : 14 * Real.log s.x ≤ s.x ^ (s.eps / 3) := by
    have := Real.log_le_log (pow_pos hx0 14) h
    rw [Real.log_pow, Scale.X', Real.log_exp] at this
    push_cast at this
    linarith
  have hle : s.x ^ (s.eps / 3) ≤ s.x ^ s.eps :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [s.eps_pos])
  constructor
  · rw [Scale.X']
    calc s.x = Real.exp (Real.log s.x) := (Real.exp_log hx0).symm
      _ ≤ Real.exp (s.x ^ (s.eps / 3)) := Real.exp_le_exp.mpr (by linarith)
  · rw [Scale.L]
    linarith
end Formalism.MainNotions.flipTwoThree
