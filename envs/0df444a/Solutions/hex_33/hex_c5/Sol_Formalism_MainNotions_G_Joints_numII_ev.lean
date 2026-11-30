-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.numII_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:45:13.006068+00:00
-- url     : https://prove2.me/submissions/e9ef5e95-3aa1-415a-8096-7c4d37fd52cd

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_fb.hex_d6.Thm_Formalism_MainNotions_G_Joints_DII_arith
import Theorems.hex_13.hex_5c.Thm_Formalism_MainNotions_G_Joints_SzII_arith
import Theorems.hex_8b.hex_dd.Thm_Formalism_MainNotions_G_Joints_Sc_le
import Theorems.hex_9c.hex_64.Thm_Formalism_MainNotions_AuxBlock8_Pf_Gp_le
import Theorems.hex_4e.hex_de.Thm_Formalism_MainNotions_AuxBlock8_Pf_cGE_nonneg
import Theorems.hex_c8.hex_f9.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_log
import Theorems.hex_69.hex_cc.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_pow
import Theorems.hex_57.hex_56.Thm_Formalism_MainNotions_AuxBlock8_Pf_first_count_le_log
import Theorems.hex_08.hex_ea.Thm_Formalism_MainNotions_AuxBlock8_Pf_k_le_x_pow_six
import Theorems.hex_de.hex_85.Thm_Formalism_MainNotions_AuxBlock8_Pf_one_le_k
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ee.hex_fb.Thm_P2M_Formalism_BasicNotions_ParameterChoice__Sc_le_dd78745ba45d
import Theorems.hex_1b.hex_39.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_b__eq_59e747ba7c53
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91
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
set_option maxHeartbeats 2000000
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C31 : ℝ) (h31 : 0 < C31) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ∀ p n' N : ℕ, p.Prime → (p : ℝ) < L.sc.p0 D.R.k → L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) → n' ≤ D.R.n → N ≤ n' →
        (n' : ℝ) * L.sc.delta1 / (C31 * Real.log L.sc.x) ≤ (N : ℝ) → NumII D L K p n' N := by
  by_cases he : 0 < eps ∧ eps < 1 / 52
  swap
  · refine Filter.Eventually.of_forall fun x D L _ h2 => ?_
    exact absurd ⟨h2 ▸ L.sc.eps_pos, h2 ▸ L.sc.eps_lt⟩ he
  obtain ⟨he0, he1⟩ := he
  have F2 := Pf.ev_log (Pf.cNE eps) 1 one_pos
  have F6 := Pf.ev_log (Pf.cNE eps) (eps / 24) (by positivity)
  have F7 := Pf.ev_log C31 (eps / 24) (by positivity)
  have F8 := Pf.ev_pow (2 * K.kII') 3 (9 / 2) (by norm_num)
  have F9 := Pf.ev_log (38 * Pf.cGE eps) (eps / 96) (by positivity)
  have WorkedExample := Pf.ev_log 1 (eps / 96) (by positivity)
  have LargeParameterEstimates := Pf.ev_log 140 (eps / 3) (by positivity)
  have F12 := Pf.ev_pow 10 (eps / 8 + eps / 48) (eps / 3) (by linarith)
  filter_upwards [F2, F6, F7, F8, F9, WorkedExample, LargeParameterEstimates, F12, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop 500,
    eventually_ge_atTop ((Pf.rE eps : ℕ) : ℝ), eventually_ge_atTop K.szII, eventually_ge_atTop (480 * K.DII)] with
    x f2 f6 f7 f8 f9 f10 f11 f12 hxe hx500 hxr hxsz hxDII D L hx heps hS p n' N hp hp0 hn'lo hn'n hNn' hNlo
  clear F2 F6 F7 F8 F9 WorkedExample LargeParameterEstimates F12
  subst hx
  subst heps
  have hx0 := Pf.sc_x_pos L.sc
  have hx1 := L.sc.one_lt_alt
  have lx1 : 1 ≤ Real.log L.sc.x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hk1 := Pf.one_le_k D
  have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by linarith
  have hk6r := Pf.k_le_x_pow_six L hS
  have hk6 : (D.R.k : ℝ) ≤ L.sc.x ^ 6 := by
    rwa [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hk6r
  have hA26 : L.sc.x ^ Scale.A = L.sc.x ^ 26 := by
    rw [show Scale.A = ((26 : ℕ) : ℝ) by unfold Scale.A; norm_num, Real.rpow_natCast]
  have hA78 : L.sc.x ^ (3 * Scale.A) = L.sc.x ^ 78 := by
    rw [show 3 * Scale.A = ((78 : ℕ) : ℝ) by unfold Scale.A; norm_num, Real.rpow_natCast]
  have hd1 : L.sc.delta1 ≤ 1 := by
    unfold Scale.delta1
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
  have hd0 := Pf.sc_delta1_pos L.sc
  have hScb := Sc_le L hS
  obtain ⟨hSN, -, hSK, -⟩ := hS
  unfold Formalism.MainNotions.SizeN Formalism.MainNotions.szTh at hSN
  unfold Formalism.MainNotions.SizeK Formalism.MainNotions.szTh at hSK
  have hklo : L.sc.x ^ (9 / 2 : ℝ) ≤ (D.R.k : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) hSK.1
  have hk4 : L.sc.x ^ 4 ≤ (D.R.k : ℝ) := by
    refine le_trans ?_ hklo
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hn3 : (D.R.n : ℝ) ≤ L.sc.x ^ 3 := by
    have := le_trans hSN.2 (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : 2 + 8 * L.sc.eps + L.sc.eps / 100 ≤ (3 : ℝ)))
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hn'3 : (n' : ℝ) ≤ L.sc.x ^ 3 := le_trans (by exact_mod_cast hn'n) hn3
  have hN3 : (N : ℝ) ≤ L.sc.x ^ 3 := le_trans (by exact_mod_cast hNn') hn'3
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hn'0 : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg _
  have hN1c := Pf.first_count_le_log L.sc hxe
  have hN1x : (N1 L.sc : ℝ) ≤ L.sc.x := by
    rw [Real.rpow_one] at f2
    linarith
  have hN10 : (0 : ℝ) ≤ (N1 L.sc : ℝ) := Nat.cast_nonneg _
  have hrx : (rG L.sc : ℝ) ≤ L.sc.x := hxr
  have hr0 : (0 : ℝ) ≤ (rG L.sc : ℝ) := Nat.cast_nonneg _
  have hxex : L.sc.x ^ L.sc.eps ≤ L.sc.x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : L.sc.eps ≤ (1 : ℝ))
    rwa [Real.rpow_one] at this
  have hloga : Real.log L.sc.a = Real.log L.sc.x + L.sc.x ^ L.sc.eps := by
    unfold Scale.a Scale.b Scale.L
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlx : Real.log L.sc.x ≤ L.sc.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hloga2 : Real.log L.sc.a ≤ 2 * L.sc.x := by rw [hloga]; linarith
  have hloga0 : 0 ≤ Real.log L.sc.a := Real.log_nonneg (Pf.sc_one_lt_a L.sc).le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : (0 : ℝ) < p := by linarith
  have hp0' : (p : ℝ) < (D.R.k : ℝ) ^ 2 * L.sc.x ^ 26 := by
    have := hp0
    unfold Scale.p0 at this
    rwa [hA26] at this
  have hx126 : L.sc.x ≤ L.sc.x ^ 26 := by
    calc L.sc.x = L.sc.x ^ 1 := (pow_one _).symm
      _ ≤ L.sc.x ^ 26 := pow_le_pow_right₀ hx1.le (by norm_num)
  unfold NumII
  rw [hA26, hA78]
  refine ⟨?_, le_trans hrx hx126, ?_, ?_, ?_, ?_, ?_⟩
  ·
    set y := L.sc.x ^ (L.sc.eps / 24) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
    have hy3 : y ^ 3 = L.sc.x ^ (L.sc.eps / 4) * L.sc.delta1 := by
      unfold Scale.delta1
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1
      push_cast
      ring
    have hCl : 0 < C31 * Real.log L.sc.x := by positivity
    have h1 : (n' : ℝ) * L.sc.delta1 ≤ (N : ℝ) * (C31 * Real.log L.sc.x) := (div_le_iff₀ hCl).1 hNlo
    have h2 : y ^ 3 ≤ (N : ℝ) * y := by
      calc y ^ 3 = L.sc.x ^ (L.sc.eps / 4) * L.sc.delta1 := hy3
        _ ≤ (n' : ℝ) * L.sc.delta1 := by gcongr
        _ ≤ (N : ℝ) * (C31 * Real.log L.sc.x) := h1
        _ ≤ (N : ℝ) * y := by gcongr
    have h3 : y ^ 2 ≤ (N : ℝ) := by
      have : y ^ 2 * y ≤ (N : ℝ) * y := by
        calc y ^ 2 * y = y ^ 3 := by ring
          _ ≤ _ := h2
      exact le_of_mul_le_mul_right this hy0
    have h4 : (N1 L.sc : ℝ) ^ 2 ≤ (N : ℝ) := by
      calc (N1 L.sc : ℝ) ^ 2 ≤ y ^ 2 := by
            have : (N1 L.sc : ℝ) ≤ y := le_trans hN1c f6
            gcongr
        _ ≤ _ := h3
    have h5 : N1 L.sc ^ 2 ≤ N := by exact_mod_cast h4
    exact le_trans h5 (Nat.le_mul_of_pos_left _ (by unfold rG; omega))
  ·
    have hZ0 : 0 < ((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4 := by positivity
    have h1 : ((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4 ≤ (p : ℝ) ^ (L1 D L.sc p) := by
      have h := Nat.le_ceil (Real.logb p (((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4))
      have h' := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p) h
      rw [Real.rpow_logb hpp (by linarith) hZ0, Real.rpow_natCast] at h'
      exact h'
    rw [hA26] at h1
    rw [zpow_sub_one₀ hpp.ne', zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpp]
    calc (D.R.k : ℝ) ^ 2 * L.sc.x ^ 78 * p ≤ (D.R.k : ℝ) ^ 2 * L.sc.x ^ 78 * ((D.R.k : ℝ) ^ 2 * L.sc.x ^ 26) := by
          gcongr
      _ = ((D.R.k : ℝ) * L.sc.x ^ 26) ^ 4 := by ring
      _ ≤ _ := h1
  ·
    have h1 : 256 * (N : ℝ) ≤ L.sc.x ^ 26 := by
      calc 256 * (N : ℝ) ≤ L.sc.x * L.sc.x ^ 3 := by gcongr; linarith
        _ = L.sc.x ^ 4 := by ring
        _ ≤ L.sc.x ^ 26 := pow_le_pow_right₀ hx1.le (by norm_num)
    calc 256 * (D.R.k : ℝ) ^ 2 * (N : ℝ) * (L.sc.x ^ 26) ^ 2 = (D.R.k : ℝ) ^ 2 * (256 * (N : ℝ)) * L.sc.x ^ 52 := by ring
      _ ≤ (D.R.k : ℝ) ^ 2 * L.sc.x ^ 26 * L.sc.x ^ 52 := by gcongr
      _ = _ := by ring
  ·
    have h3 : L.sc.x ≤ L.sc.x ^ 3 := by
      calc L.sc.x = L.sc.x ^ 1 := (pow_one _).symm
        _ ≤ L.sc.x ^ 3 := pow_le_pow_right₀ hx1.le (by norm_num)
    have h4 : 4 * L.sc.x ≤ L.sc.x ^ 4 := by
      calc 4 * L.sc.x ≤ L.sc.x ^ 3 * L.sc.x := by gcongr; linarith
        _ = L.sc.x ^ 4 := by ring
    have h : (N1 L.sc : ℝ) + 2 * (rG L.sc : ℝ) + (rG L.sc : ℝ) ≤ (D.R.k : ℝ) := by
      calc (N1 L.sc : ℝ) + 2 * (rG L.sc : ℝ) + (rG L.sc : ℝ) ≤ L.sc.x + 2 * L.sc.x + L.sc.x := by gcongr
        _ = 4 * L.sc.x := by ring
        _ ≤ L.sc.x ^ 4 := h4
        _ ≤ _ := hk4
    exact_mod_cast h
  ·
    have hkII0 : 0 ≤ K.kII' := hK.2.2.2.2.2.2.1
    have h3' : L.sc.x ^ (3 : ℝ) = L.sc.x ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h3'] at f8
    calc K.kII' * (N1 L.sc : ℝ) ^ 2 * Real.log L.sc.a ≤ K.kII' * L.sc.x ^ 2 * (2 * L.sc.x) := by gcongr
      _ = 2 * K.kII' * L.sc.x ^ 3 := by ring
      _ ≤ _ := le_trans f8 hklo
  ·
    have hsz0 : 0 ≤ K.szII := hK.2.2.2.2.2.1
    have hDII0 : 0 ≤ K.DII := hK.2.2.2.2.1
    have hb0 := Pf.sc_b'_nonneg L.sc
    have hb1 : 1 ≤ L.sc.b' := by
      rw [Pf.b'_eq]
      have h1 : L.sc.x ^ (L.sc.eps / 3) ≤ L.sc.x ^ L.sc.eps := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      have h2 : 1 ≤ Real.exp (L.sc.x ^ L.sc.eps - L.sc.x ^ (L.sc.eps / 3)) := Real.one_le_exp (by linarith)
      nlinarith
    have hcG0 : 0 ≤ cG L := by unfold cG; have := L.Sc_pos; linarith
    have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' / 4 := div_le_div_of_nonneg_left hb0 (by norm_num) (by linarith)
    have hcG : cG L ≤ L.sc.b' := by unfold cG; linarith
    have hc00 : 0 ≤ c0num L := by unfold c0num; linarith
    have hc0 : c0num L ≤ 5 * L.sc.b' := by
      unfold c0num
      linarith
    have hQ0 : 0 < Qp L.sc p := by unfold Qp; positivity
    have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hlp : Real.log p ≤ 38 * Real.log L.sc.x := by
      have h1 : (p : ℝ) ≤ L.sc.x ^ 38 := by
        calc (p : ℝ) ≤ (D.R.k : ℝ) ^ 2 * L.sc.x ^ 26 := hp0'.le
          _ ≤ (L.sc.x ^ 6) ^ 2 * L.sc.x ^ 26 := by gcongr
          _ = L.sc.x ^ 38 := by ring
      have := Real.log_le_log hpp h1
      rw [Real.log_pow] at this
      push_cast at this
      exact this
    have hcGE := Pf.cGE_nonneg L.sc.eps he0
    have hlQ : Real.log (Qp L.sc p) ≤ L.sc.x ^ (L.sc.eps / 8 + L.sc.eps / 48) := by
      unfold Qp
      rw [Real.log_pow]
      have hG := Pf.Gp_le L.sc hxe
      have hx8 : 0 ≤ L.sc.x ^ (L.sc.eps / 8) := Real.rpow_nonneg hx0.le _
      calc (Gp L.sc : ℝ) * Real.log p
          ≤ (Pf.cGE L.sc.eps * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)) * (38 * Real.log L.sc.x) := by gcongr
        _ = (38 * Pf.cGE L.sc.eps * Real.log L.sc.x) * (1 * Real.log L.sc.x) * L.sc.x ^ (L.sc.eps / 8) := by ring
        _ ≤ L.sc.x ^ (L.sc.eps / 96) * L.sc.x ^ (L.sc.eps / 96) * L.sc.x ^ (L.sc.eps / 8) := by
            have q1 : 0 ≤ 1 * Real.log L.sc.x := by linarith
            gcongr
        _ = L.sc.x ^ (L.sc.eps / 8 + L.sc.eps / 48) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
            congr 1
            ring
    have hQE : Qp L.sc p ≤ Real.exp (L.sc.x ^ (L.sc.eps / 8 + L.sc.eps / 48)) := by
      rw [← Real.exp_log hQ0]
      exact Real.exp_le_exp.2 hlQ
    have hlb0 : 0 ≤ Real.logb p L.sc.a := Real.logb_nonneg (by linarith) (Pf.sc_one_lt_a L.sc).le
    have hlb : Real.logb p L.sc.a ≤ 4 * L.sc.x := by
      unfold Real.logb
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hlp : (1 / 2 : ℝ) ≤ Real.log p := le_trans hl2 (Real.log_le_log (by norm_num) hp2)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hNp0 : 0 ≤ NplusF L.sc n' := by unfold NplusF; positivity
    have hNp : NplusF L.sc n' ≤ 40 * L.sc.x ^ 3 := by
      unfold NplusF
      have := mul_le_mul hn'3 hd1 hd0.le (by positivity)
      nlinarith
    have hDIIf : ((DIIf K L p n' : ℕ) : ℝ) ≤ L.sc.x ^ 18 * L.sc.b' := by
      unfold DIIf
      have hW0 : 0 ≤ K.DII * NplusF L.sc n' * ((N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2) *
          Real.logb p L.sc.a + 2 * (rG L.sc : ℝ) * (n' : ℝ) * cG L + (rG L.sc : ℝ) * NplusF L.sc n' * c0num L := by
        positivity
      have h1 := Nat.ceil_lt_add_one hW0
      have h2 := DII_arith L.sc.x K.DII (NplusF L.sc n') (N1 L.sc : ℝ) (rG L.sc : ℝ) (D.R.k : ℝ)
        (Real.logb p L.sc.a) (n' : ℝ) (cG L) (c0num L) L.sc.b' hx500 hDII0 hNp0 hN10 hr0 hk0.le hlb0 hn'0 hcG0 hc00
        hxDII hNp hN1x hrx hk6 hlb hn'3 hcG hc0 hb1
      linarith
    apply SzII_arith L.sc.x K.szII _ _ _ _ _ _ _ _ _
      (Real.exp (L.sc.x ^ (L.sc.eps / 8 + L.sc.eps / 48)) ^ 5) L.sc.b' _ hx500 hsz0 hk0.le hr0 hN0 hn'0 (by positivity)
      (Nat.cast_nonneg _) hcG0 hc00 hxsz hk6 hrx hN3 hn'3 (by gcongr) hDIIf hcG hc0 hb1 rfl

    set E := Real.exp (L.sc.x ^ (L.sc.eps / 8 + L.sc.eps / 48)) ^ 5 with hE
    have hE1 : 1 ≤ E := one_le_pow₀ (Real.one_le_exp (Real.rpow_nonneg hx0.le _))
    have hX'0 : 0 < L.sc.X' := by unfold Scale.X'; exact Real.exp_pos _
    have hab : L.sc.a = L.sc.b' * L.sc.X' := by unfold Scale.b'; field_simp
    have hX : L.sc.x ^ 70 * E ≤ L.sc.X' := by
      have e1 : L.sc.x ^ 70 = Real.exp ((70 : ℕ) * Real.log L.sc.x) := by
        rw [Real.exp_nat_mul, Real.exp_log hx0]
      rw [hE, ← Real.exp_nat_mul, e1, ← Real.exp_add]
      unfold Scale.X'
      apply Real.exp_le_exp.2
      push_cast
      linarith
    have h69 : 1 ≤ L.sc.x ^ 69 := one_le_pow₀ hx1.le
    have h69E : 1 ≤ L.sc.x ^ 69 * E := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ L.sc.x ^ 69 * E := by gcongr
    have h70 : L.sc.x ^ 69 * E + 1 ≤ L.sc.X' := by
      have : 2 * (L.sc.x ^ 69 * E) ≤ L.sc.x ^ 70 * E := by
        calc 2 * (L.sc.x ^ 69 * E) ≤ L.sc.x * (L.sc.x ^ 69 * E) := by gcongr; linarith
          _ = L.sc.x ^ 70 * E := by ring
      linarith
    have := mul_le_mul_of_nonneg_right h70 hb0
    rw [hab]
    nlinarith
end Formalism.MainNotions.G.Joints
