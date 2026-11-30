-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.second_level_lt_good_of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:43.168472+00:00
-- url     : https://prove2.me/submissions/b5807424-4d6b-416d-bb34-236db1ec23a2

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
import Theorems.hex_40.hex_8e.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_inv_delta1
import Theorems.hex_47.hex_ee.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_k_le_x_pow_six
import Theorems.hex_5e.hex_3d.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_one_le_k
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) (hx : Real.exp 1 ≤ L.sc.x)
    (h : 514 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 8)) : L2 D L.sc < goodU L.sc.delta1 := by
  have hx0 : 0 < L.sc.x := lt_trans zero_lt_one L.sc.one_lt_alt
  have hL : 1 ≤ Real.log L.sc.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hk1 := one_le_k D
  have hk6 := k_le_x_pow_six L hS
  have hlogk : Real.log (D.R.k : ℝ) ≤ 6 * Real.log L.sc.x := by
    calc Real.log (D.R.k : ℝ) ≤ Real.log (L.sc.x ^ (6 : ℝ)) := Real.log_le_log (by linarith) hk6
      _ = 6 * Real.log L.sc.x := by rw [Real.log_rpow hx0]
  have hlog2 := Real.log_two_gt_d9
  have hL1 : ∀ p : ℕ, p.Prime → L1 D L.sc p ≤ ⌈186 * Real.log L.sc.x⌉₊ := by
    intro p hp
    unfold L1
    apply Nat.ceil_mono
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have hlp0 : 0 < Real.log p := by linarith
    have hk0 : (D.R.k : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hxA : L.sc.x ^ Scale.A ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hy : Real.log (((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4) =
        4 * (Real.log D.R.k + Scale.A * Real.log L.sc.x) := by
      rw [Real.log_pow, Real.log_mul hk0 hxA, Real.log_rpow hx0]
      push_cast
      ring
    have hy0 : 0 ≤ Real.log (D.R.k : ℝ) := Real.log_nonneg hk1
    have hA : Scale.A = 26 := rfl
    unfold Real.logb
    rw [hy, div_le_iff₀ hlp0, hA]
    have hLn : (0 : ℝ) ≤ 186 * Real.log L.sc.x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlp hLn, mul_le_mul_of_nonneg_left hlog2.le hLn]
  have hSup : sSup {l | ∃ p : ℕ, p.Prime ∧ D.host.cls p = PrimeClass.inertClass ∧ l = L1 D L.sc p} ≤
      ⌈186 * Real.log L.sc.x⌉₊ := by
    apply csSup_le'
    rintro l ⟨p, hp, -, rfl⟩
    exact hL1 p hp
  have hL2 : L2 D L.sc ≤ 2 * ⌈186 * Real.log L.sc.x⌉₊ := by
    unfold L2
    exact Nat.mul_le_mul_left 2 hSup
  have hL2r : (L2 D L.sc : ℝ) ≤ 2 * (⌈186 * Real.log L.sc.x⌉₊ : ℝ) := by exact_mod_cast hL2
  have hceil := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 186 * Real.log L.sc.x)
  have hU : L.sc.x ^ (L.sc.eps / 8) ≤ (goodU L.sc.delta1 : ℝ) := by
    unfold goodU
    rw [inv_delta1]
    exact Nat.le_ceil _
  have hlt : (L2 D L.sc : ℝ) < goodU L.sc.delta1 := by linarith
  exact_mod_cast hlt
end Formalism.MainNotions.AuxBlock8.Pf.St
