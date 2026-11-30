-- Prove2me | solution 1 for GlobalTheory.PowerEqOneClose.eq_one_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:24:05.231241+00:00
-- url     : https://prove2.me/submissions/6bcc0d8b-6941-4f6e-bb8c-f6643a1fa5d1

import Mathlib
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfPowEqOne
import Theorems.hex_ef.hex_dc.Thm_GlobalTheory_PowerEqOneClose_norm_geom_sum_sub_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.PowerEqOneClose
namespace GlobalTheory.PowerEqOneClose
theorem _root_.solution {K : Type u_1} [NormedField K] [IsUltrametricDist K] (m : ℕ)
    (hm : ‖(m : K)‖ = (1 : ℝ)) (u : K) (hu : u ^ m = (1 : K)) (h : ‖u - (1 : K)‖ < (1 : ℝ)) :
    u = (1 : K) := by
  have hu1 : ‖u‖ ≤ 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le norm_one.le)
  have hs := norm_geom_sum_sub_le u hu1 m
  have hg : (∑ i ∈ Finset.range m, u ^ i) * (u - 1) = 0 := by
    rw [geom_sum_mul, hu, sub_self]
  rcases mul_eq_zero.mp hg with h0 | h0
  · rw [h0, zero_sub, norm_neg, hm] at hs
    exact absurd h (not_lt.mpr hs)
  · exact sub_eq_zero.mp h0
end GlobalTheory.PowerEqOneClose
