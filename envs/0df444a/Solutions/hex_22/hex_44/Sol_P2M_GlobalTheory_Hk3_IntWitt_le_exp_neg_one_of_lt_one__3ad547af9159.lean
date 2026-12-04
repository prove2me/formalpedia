-- Prove2me | solution 1 for P2M_GlobalTheory_Hk3_IntWitt_le_exp_neg_one_of_lt_one__3ad547af9159
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:59.199793+00:00
-- url     : https://prove2.me/submissions/7764a1e2-1f8f-499f-89cc-526fe06ac8cb

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_7e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralDualOfIndependentModUniformizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWitt
namespace GlobalTheory.Hk3.IntWitt
theorem _root_.solution {x : WithZero (Multiplicative ℤ)} (h : x < 1) :
    x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega
end GlobalTheory.Hk3.IntWitt
