-- Prove2me | solution 1 for ULHC.T.stepT_ret
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:15:56.41532+00:00
-- url     : https://prove2.me/submissions/fc88126c-2a32-4d4a-b82c-d1760dbb2b5c

import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
import Definitions.hex_7b.hex_2a.Def_ULHC_CostMinPath
import Definitions.hex_90.hex_19.Def_ULHC_Timed_MinPath
import Theorems.hex_3e.hex_b4.Thm_ULHC_T_lookT_ret
import Theorems.hex_b2.hex_5a.Thm_ULHC_T_aminT_ret
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_21.hex_28.Thm_ULHC_Good_step
import Theorems.hex_6e.hex_14.Thm_ULHC_T_ret_bind
import Theorems.hex_0e.hex_27.Thm_ULHC_T_ret_pure
import Theorems.hex_02.hex_a9.Thm_ULHC_T_ret_tick
import Theorems.hex_e5.hex_b4.Thm_ULHC_T_time_bind
import Theorems.hex_b9.hex_2c.Thm_ULHC_T_time_pure
import Theorems.hex_6c.hex_8d.Thm_ULHC_T_time_tick
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v
attribute [local simp] ULHC.T.ret_bind
attribute [local simp] ULHC.T.ret_pure
attribute [local simp] ULHC.T.ret_tick
attribute [local simp] ULHC.T.time_bind
attribute [local simp] ULHC.T.time_pure
attribute [local simp] ULHC.T.time_tick


attribute [local simp] ULHC.T.lookT_ret
attribute [local simp] ULHC.T.aminT_ret

set_option autoImplicit true
open ULHC ULHC.T
variable {α : Type} [DecidableEq α]
variable (NL : List α) (mid tgt : α → Bool) (edgeT : α → α → TimeM Bool) (w : α → ℕ)
namespace ULHC.T
theorem _root_.solution (tbl : List (α × Option (ℕ × List α))) (x : α) :
    (stepT NL mid tgt edgeT w tbl x).ret =
      MP.step NL mid tgt (fun a b => (edgeT a b).ret) w (fun y => MP.look y tbl) x := by
  unfold stepT MP.step
  by_cases h1 : tgt x = true
  · simp [h1]
  · by_cases h2 : mid x = true
    · simp only [h1, h2, ret_bind, Bool.false_eq_true, ite_false, ite_true, aminT_ret,
        lookT_ret, ret_pure, extend]
    · simp [h1, h2]
end ULHC.T
