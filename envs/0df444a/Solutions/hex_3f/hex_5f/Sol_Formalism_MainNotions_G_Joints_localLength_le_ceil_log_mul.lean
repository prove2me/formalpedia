-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.localLength_le_ceil_log_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:30:50.89407+00:00
-- url     : https://prove2.me/submissions/e53b28b4-f4bd-428f-85b0-48f776c5114a

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) (hx : Real.exp 1 ≤ L.sc.x) (p : ℕ)
    (hp : p.Prime) : L1 D L.sc p ≤ ⌈256 * Real.log L.sc.x⌉₊ := by

  have hS' := hS
  unfold Formalism.MainNotions.SizesAt at hS'
  obtain ⟨-, -, hK, -⟩ := hS'
  unfold Formalism.MainNotions.SizeK at hK
  unfold Formalism.MainNotions.szTh at hK
  unfold Formalism.MainNotions.G.L1
  apply Nat.ceil_le_ceil
  have hx0 : 0 < L.sc.x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlogx : 1 ≤ Real.log L.sc.x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlogp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hl2 : (0.69:ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogp0 : 0 < Real.log p := by linarith
  have heps := L.sc.eps_lt
  have hepos := L.sc.eps_pos
  have hA : Scale.A = 26 := rfl
  have hy : Real.log (((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4) ≤
      4 * ((9 / 2 + 10 * L.sc.eps + L.sc.eps / 100) + 26) * Real.log L.sc.x := by
    rcases Nat.eq_zero_or_pos D.R.k with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul, zero_pow (by norm_num), Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have hk0 : (0:ℝ) < D.R.k := by exact_mod_cast h0
      rw [Real.log_pow, Real.log_mul hk0.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0, hA]
      have hlk : Real.log D.R.k ≤ (9 / 2 + 10 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x := by
        have := Real.log_le_log hk0 hK.2
        rwa [Real.log_rpow hx0] at this
      push_cast
      nlinarith [hlk]
  rw [Real.logb, div_le_iff₀ hlogp0]
  have c1 : 4 * ((9 / 2 + 10 * L.sc.eps + L.sc.eps / 100) + 26) ≤ 123 := by linarith
  have c2 : 4 * ((9 / 2 + 10 * L.sc.eps + L.sc.eps / 100) + 26) * Real.log L.sc.x ≤ 123 * Real.log L.sc.x :=
    mul_le_mul_of_nonneg_right c1 (by linarith)
  have c3 : 256 * Real.log L.sc.x * 0.69 ≤ 256 * Real.log L.sc.x * Real.log p :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith
end Formalism.MainNotions.G.Joints
