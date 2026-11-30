-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_big_le_b__4c2bc2ff976a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:04:02.564155+00:00
-- url     : https://prove2.me/submissions/8dc279b9-82dc-4d06-913e-d2d3b12a8a32

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_1b.hex_39.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_b__eq_59e747ba7c53
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) (n : ℕ) (u : ℝ) (h : n * Real.log s.x + u + s.x ^ (s.eps / 3) ≤ s.x ^ s.eps) :
    s.x ^ (n + 1) * Real.exp u ≤ s.b' := by
  have hx0 := sc_x_pos s
  rw [b'_eq, pow_succ, mul_comm (s.x ^ n) s.x, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  have : s.x ^ n = Real.exp (n * Real.log s.x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx0]
  rw [this, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)
end Formalism.MainNotions.AuxBlock8.Pf
