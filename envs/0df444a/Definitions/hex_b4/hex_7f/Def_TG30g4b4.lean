-- Prove2me | Definitions.hex_b4.hex_7f.Def_TG30g4b4
-- name    : TG30g4b4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:26:27.712376+00:00
-- url     : https://prove2.me/theorems/b47f1539-d03f-55f3-a80f-473fe219532b
-- title:
--   Type I port chunk TG30g4b4
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG30g4b4
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_43.hex_02.Def_TG30g4a5
import Definitions.hex_87.hex_13.Def_TG30g3bc
import Definitions.hex_81.hex_88.Def_TG22Clean
import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem log_mul_div_anti {V q₀ q : ℝ} (hV : 0 < V) (hq₀ : 0 < q₀) (hq : q₀ ≤ q)
    (he : rexp 1 ≤ V * q₀) : Real.log (V * q) / q ≤ Real.log (V * q₀) / q₀ := by
  have h := Real.log_div_self_antitoneOn (Set.mem_Ici.2 he)
    (Set.mem_Ici.2 (he.trans (mul_le_mul_of_nonneg_left hq hV.le)))
    (mul_le_mul_of_nonneg_left hq hV.le)
  simp only at h
  have hq0 : 0 < q := by linarith
  have e1 : Real.log (V * q) / q = V * (Real.log (V * q) / (V * q)) := by field_simp
  have e2 : Real.log (V * q₀) / q₀ = V * (Real.log (V * q₀) / (V * q₀)) := by field_simp
  rw [e1, e2]; exact mul_le_mul_of_nonneg_left h hV.le

set_option maxHeartbeats 4000000 in
/-- (4.50) at the second parameters: `≤ 6.07 L T²`. -/
theorem b450_second {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hc : SecondCase T δ q) :
    bound_4_50 (T ^ 3) δ q (U2 T) (V2 T) ≤ 6.07 * Real.log T * T ^ 2 := by
  have hT0 : 0 < T := by linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hq1 := h.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hU := U2_le hT0
  have hU' := U2_ge' hT
  have hU0 := U2_pos hT
  have hV := V2_le hT0
  have hV' := V2_ge' hT
  have hV0 : (0 : ℝ) < V2 T := by linarith
  have hqQ : (q : ℝ) ≤ T ^ 2 / 349 := h.2.2.2.2
  unfold bound_4_50
  simp only []
  -- First term.
  have hl18 : Real.log (T ^ 2 / 18) ≤ 2 * L - 2.89 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    have := le_log_num (z := 18) 2 0.89 (by norm_num) (by norm_num) (by norm_num [taylor6])
    norm_num at this; push_cast; linarith
  have t1 : T ^ 3 / (2 * q) * minInv c₀ (π * δ) * Real.log (V2 T * q) ≤ 3 * T ^ 2 * (2 * L - 2.89) := by
    rcases hc with hc | hc
    · -- `q > T/6`: monotonicity of `log(Vq)/q`.
      have hmi : minInv c₀ (π * δ) ≤ 1 := by
        unfold minInv; split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      have he : rexp 1 ≤ V2 T * (T / 6) := by
        have := Real.exp_one_lt_d9; nlinarith
      have hmono := log_mul_div_anti hV0 (by positivity : (0 : ℝ) < T / 6) hc.le he
      have hlV0 : 0 ≤ Real.log (V2 T * q) := Real.log_nonneg (by nlinarith)
      have h1 : T ^ 3 / (2 * q) * Real.log (V2 T * q) ≤ 3 * T ^ 2 * Real.log (V2 T * (T / 6)) := by
        have e1 : T ^ 3 / (2 * q) * Real.log (V2 T * q) = T ^ 3 / 2 * (Real.log (V2 T * q) / q) := by
          field_simp
        have e2 : 3 * T ^ 2 * Real.log (V2 T * (T / 6)) = T ^ 3 / 2 * (Real.log (V2 T * (T / 6)) / (T / 6)) := by
          field_simp; ring
        rw [e1, e2]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
      have h2 : Real.log (V2 T * (T / 6)) ≤ 2 * L - 2.89 := by
        have := Real.log_le_log (by positivity) (show V2 T * (T / 6) ≤ T ^ 2 / 18 by nlinarith)
        linarith
      calc T ^ 3 / (2 * q) * minInv c₀ (π * δ) * Real.log (V2 T * q)
          ≤ T ^ 3 / (2 * q) * 1 * Real.log (V2 T * q) := by gcongr
        _ ≤ 3 * T ^ 2 * Real.log (V2 T * (T / 6)) := by rw [mul_one]; exact h1
        _ ≤ _ := by gcongr
    · have hxm : T ^ 3 / (2 * q) * minInv c₀ (π * δ) ≤ 3 * T ^ 2 :=
        (mul_le_mul_of_nonneg_left (g4_minInv_le_delta0 δ) (by positivity)).trans
          (xq_delta0_le hT h (Or.inr hc))
      have hlV0 : 0 ≤ Real.log (V2 T * q) := Real.log_nonneg (by nlinarith)
      have h2 : Real.log (V2 T * q) ≤ 2 * L - 2.89 := by
        have := Real.log_le_log (by positivity) (show V2 T * (q : ℝ) ≤ T ^ 2 / 18 by nlinarith [hc.1])
        linarith
      exact mul_le_mul hxm h2 hlV0 (by positivity)
  -- Second term: negligible.
  have hk : (1 / 4 - 1 / π ^ 2) * c₀ ≤ 4.7584 := by
    have : 0.1013 ≤ 1 / π ^ 2 := by
      have h := Real.pi_lt_d4
      have h2 : π ^ 2 < 3.1416 ^ 2 := pow_lt_pow_left₀ h Real.pi_pos.le (by norm_num)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : c₀ = 32 := rfl
    nlinarith
  have hk0 : 0 ≤ (1 / 4 - 1 / π ^ 2) * c₀ := by
    have : 1 / π ^ 2 ≤ 1 / 4 := by
      have := Real.pi_gt_d4
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : (0 : ℝ) < c₀ := by norm_num [c₀]
    nlinarith
  have hD : (U2 T : ℝ) * V2 T ≤ 408.3334 * T ^ 2 := by nlinarith
  have hlV : Real.log (V2 T) ≤ L := Real.log_le_log hV0 (by linarith)
  have hlV0 : 0 ≤ Real.log (V2 T) := Real.log_nonneg (by linarith)
  have hlq : Real.log q ≤ 2 * L := by
    have := Real.log_le_log hq0 (hqQ.trans (show T ^ 2 / 349 ≤ T ^ 2 by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]))
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1'
  have s1 : ((U2 T : ℝ) * V2 T) ^ 2 * Real.log (V2 T) / (2 * q * T ^ 3) ≤ 83368.1 * T * L := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((U2 T : ℝ) * V2 T) ^ 2 ≤ (408.3334 * T ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD 2
    have : ((U2 T : ℝ) * V2 T) ^ 2 * Real.log (V2 T) ≤ (408.3334 * T ^ 2) ^ 2 * L :=
      mul_le_mul h1 hlV hlV0 (by positivity)
    have hL0 : 0 ≤ L := by linarith
    have e : (408.3334 * T ^ 2) ^ 2 * L ≤ 83368.1 * T * L * (2 * q * T ^ 3) := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq1') (pow_pos hT0 4).le) hL0,
        mul_nonneg (pow_pos hT0 4).le hL0]
    linarith
  have s2 : 3 * c₄ / 2 * ((U2 T : ℝ) * V2 T ^ 2 / T ^ 3) ≤ 213 := by
    unfold c₄
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (V2 T : ℝ) ^ 2 ≤ (T / 3) ^ 2 := pow_le_pow_left₀ hV0.le hV 2
    nlinarith [pow_pos hT0 3, mul_le_mul hU this (by positivity) (by positivity)]
  have s3 : 3 / 2 * (((U2 T : ℝ) + 1) ^ 2 * V2 T / (2 * T ^ 3) * Real.log q) ≤ 750400 * L := by
    have h1 : ((U2 T : ℝ) + 1) ^ 2 * V2 T / (2 * T ^ 3) ≤ 250105 := by
      rw [div_le_iff₀ (by positivity)]
      have : ((U2 T : ℝ) + 1) ^ 2 ≤ (1225.0001 * T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [pow_pos hT0 3, mul_le_mul this hV (by positivity) (by positivity)]
    nlinarith [mul_le_mul h1 hlq hlq0 (by norm_num)]
  have s0 : 0 ≤ ((U2 T : ℝ) * V2 T) ^ 2 * Real.log (V2 T) / (2 * q * T ^ 3) + 3 * c₄ / 2 *
      ((U2 T : ℝ) * V2 T ^ 2 / T ^ 3) + 3 / 2 * (((U2 T : ℝ) + 1) ^ 2 * V2 T / (2 * T ^ 3) * Real.log q) := by
    unfold c₄; positivity
  have t2 : (1 / 4 - 1 / π ^ 2) * c₀ * (((U2 T : ℝ) * V2 T) ^ 2 * Real.log (V2 T) / (2 * q * T ^ 3) +
      3 * c₄ / 2 * ((U2 T : ℝ) * V2 T ^ 2 / T ^ 3) +
      3 / 2 * (((U2 T : ℝ) + 1) ^ 2 * V2 T / (2 * T ^ 3) * Real.log q)) ≤ 0.0001 * T ^ 2 + 0.07 * L * T ^ 2 := by
    have h1 : 83368.1 * T * L + 213 + 750400 * L ≤ 0.0141 * L * T ^ 2 + 0.00001 * T ^ 2 := by
      have : 83368.1 * T ≤ 0.0139 * T ^ 2 := by nlinarith
      have : 750400 ≤ 0.0002 * T ^ 2 := by nlinarith
      have : 213 ≤ 0.00001 * T ^ 2 := by nlinarith
      have hL0 : 0 ≤ L := by linarith
      nlinarith
    have h2 := mul_le_mul hk (show _ ≤ 0.0141 * L * T ^ 2 + 0.00001 * T ^ 2 by linarith) s0 (by norm_num)
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_nonneg hL0 (sq_nonneg T), sq_nonneg T]
  have hL0 : 0 ≤ L := by linarith
  nlinarith [mul_nonneg hL0 (sq_nonneg T), sq_nonneg T]

set_option maxHeartbeats 8000000 in
/-- (4.51) at the second parameters in case (a). -/
theorem b451_second {T : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : T / 6 < q) (hqQ : (q : ℝ) ≤ T ^ 2 / 349) :
    bound_4_51 (T ^ 3) q (U2 T) (V2 T) ≤
      (0.031 * Real.log T ^ 2 + 3025.5 * Real.log T + 8360) * T ^ 2 := by
  have hT0 : 0 < T := by linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hL0 : 0 ≤ L := by linarith
  have hsT := g4_sqrt_ge_2449 hT
  have hss : √T * √T = T := Real.mul_self_sqrt hT0.le
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨hD1, hD2, hlD⟩ := D2_facts hT
  have hA := c1_second hT
  have hc1 := c1_second' hT
  obtain ⟨hc2a, hc2b⟩ := g4_c₂_bounds
  obtain ⟨hc0a, hc0b⟩ := g4_sqrt_c₀_bounds
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have hη := g4_eta2'L1_le
  have hη0 := eta2'L1_pos
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hq349 : (q : ℝ) * 349 ≤ T ^ 2 := by rwa [le_div_iff₀ (by norm_num)] at hqQ
  unfold bound_4_51
  simp only []
  set D := (U2 T : ℝ) * V2 T with hDdef
  have hD0 : 0 < D := by nlinarith
  set c₁ := 1 + eta2'L1 / (T ^ 3 / D)
  have hc10 : 1 ≤ c₁ := by
    have : 0 ≤ eta2'L1 / (T ^ 3 / D) := by positivity
    show 1 ≤ 1 + eta2'L1 / (T ^ 3 / D); linarith
  have hA0 : 0 ≤ 2 * √(c₀ * c₁) / π := by positivity
  have hlD0 : 0 ≤ Real.log D := Real.log_nonneg (by nlinarith)
  -- Main term `D log(D/√e)`.
  have t1 : D * Real.log (D / √(rexp 1)) ≤ 408.3334 * T ^ 2 * (2 * L + 5.5122) := by
    have h1 : Real.log (D / √(rexp 1)) = Real.log D - 1 / 2 := by
      rw [Real.log_div hD0.ne' (Real.sqrt_pos.2 (Real.exp_pos 1)).ne', Real.log_sqrt
        (Real.exp_pos 1).le, Real.log_exp]
    have h2 : 0 ≤ Real.log D - 1 / 2 := by
      have : 1 ≤ Real.log D := by
        rw [Real.le_log_iff_exp_le hD0]; nlinarith
      linarith
    rw [h1]; exact mul_le_mul hD2 (by linarith) h2 (by positivity)
  -- `q(√3 log 3D + (2 + log D/2) log⁺(2D/q))`.
  have t2 : (q : ℝ) * (√3 * Real.log (3 * D) + (2 + Real.log D / 2) * logPlus (D / (q / 2))) ≤
      (0.0028654 * L ^ 2 + 0.048617 * L + 0.15718) * T ^ 2 := by
    have hs3 : √3 ≤ 1.7321 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hl3 : Real.log (3 * D) ≤ 2 * L + 7.111 := by
      rw [Real.log_mul (by norm_num) hD0.ne']
      have := log_le_num (z := 3) 1 0.0987 (by norm_num) (by norm_num) (by norm_num [taylor6])
      norm_num at this; linarith
    have hl30 : 0 ≤ Real.log (3 * D) := Real.log_nonneg (by nlinarith)
    have hlp : logPlus (D / (q / 2)) ≤ L + 8.497 := by
      unfold logPlus
      refine max_le ?_ (by linarith)
      have h1 : D / (q / 2) ≤ 4900.0008 * T := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : Real.log (4900.0008 * T) ≤ L + 8.497 := by
        rw [Real.log_mul (by norm_num) hT0.ne']
        have := log_le_num (z := 4900.0008) 8 0.497 (by norm_num) (by norm_num) (by norm_num [taylor6])
        norm_num at this ⊢; linarith
      exact (Real.log_le_log (by positivity) h1).trans h2
    have hlp0 : 0 ≤ logPlus (D / (q / 2)) := logPlus_nonneg _
    have hin : √3 * Real.log (3 * D) + (2 + Real.log D / 2) * logPlus (D / (q / 2)) ≤
        1.7321 * (2 * L + 7.111) + (L + 5.0061) * (L + 8.497) := by
      have h1 : √3 * Real.log (3 * D) ≤ 1.7321 * (2 * L + 7.111) :=
        mul_le_mul hs3 hl3 hl30 (by norm_num)
      have h2 : (2 + Real.log D / 2) * logPlus (D / (q / 2)) ≤ (L + 5.0061) * (L + 8.497) :=
        mul_le_mul (by linarith) hlp hlp0 (by linarith)
      linarith
    have hin0 : 0 ≤ √3 * Real.log (3 * D) + (2 + Real.log D / 2) * logPlus (D / (q / 2)) := by
      positivity
    calc (q : ℝ) * (√3 * Real.log (3 * D) + (2 + Real.log D / 2) * logPlus (D / (q / 2)))
        ≤ (T ^ 2 / 349) * (1.7321 * (2 * L + 7.111) + (L + 5.0061) * (L + 8.497)) :=
          mul_le_mul hqQ hin hin0 (by positivity)
      _ ≤ _ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          have h1 := mul_nonneg (sq_nonneg L) (sq_nonneg T)
          nlinarith [sq_nonneg T, mul_nonneg hL0 (sq_nonneg T)]
  have tA : 2 * √(c₀ * c₁) / π * (D * Real.log (D / √(rexp 1)) +
      (q : ℝ) * (√3 * Real.log (3 * D) + (2 + Real.log D / 2) * logPlus (D / (q / 2)))) ≤
      3.6021 * (408.3334 * T ^ 2 * (2 * L + 5.5122) +
        (0.0028654 * L ^ 2 + 0.048617 * L + 0.15718) * T ^ 2) := by
    have h0 : 0 ≤ D * Real.log (D / √(rexp 1)) +
        (q : ℝ) * (√3 * Real.log (3 * D) + (2 + Real.log D / 2) * logPlus (D / (q / 2))) := by
      have : 0 ≤ Real.log (D / √(rexp 1)) := Real.log_nonneg (by
        rw [le_div_iff₀ (Real.sqrt_pos.2 (Real.exp_pos 1)), one_mul]
        have : √(rexp 1) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
        nlinarith)
      have : 0 ≤ logPlus (D / (q / 2)) := logPlus_nonneg _
      have : 0 ≤ Real.log (3 * D) := Real.log_nonneg (by nlinarith)
      positivity
    exact mul_le_mul hA (by linarith) h0 (by norm_num)
  -- `(3c₁/2)(x/q) log D log⁺(qD/c₂x)`.
  have tB : 3 * c₁ / 2 * (T ^ 3 / q) * Real.log D * logPlus (D / (c₂ * T ^ 3 / q)) ≤
      (83.31 * L + 250.44) * T ^ 2 := by
    set w := D / (c₂ * T ^ 3 / q) with hwdef
    set w₀ := D / (c₂ * T ^ 3 / (T / 6)) with hw₀def
    have e6 : c₂ * T ^ 3 / (T / 6) = 6 * c₂ * T ^ 2 := by field_simp
    have hw₀e : rexp 1 ≤ w₀ := by
      rw [hw₀def, le_div_iff₀ (by positivity), e6]
      have : rexp 1 * (6 * c₂ * T ^ 2) ≤ 2.72 * (6 * 0.6715 * T ^ 2) := by
        have : 6 * c₂ * T ^ 2 ≤ 6 * 0.6715 * T ^ 2 := by nlinarith [sq_nonneg T]
        exact mul_le_mul (by linarith) this (by positivity) (by norm_num)
      nlinarith [sq_nonneg T]
    have hww₀ : w₀ ≤ w := by
      rw [hwdef, hw₀def]
      apply div_le_div_of_nonneg_left hD0.le (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hq.le
    have hw1 : 1 ≤ w := le_trans (by linarith) (hw₀e.trans hww₀)
    have hlog : logPlus w = Real.log w := g4_logPlus_le_log hw1
    have hmono := Real.log_div_self_antitoneOn (Set.mem_Ici.2 hw₀e) (Set.mem_Ici.2 (hw₀e.trans hww₀))
      hww₀
    simp only at hmono
    have hw₀u : Real.log w₀ ≤ 4.6264 := by
      have h1 : w₀ ≤ 102.13 := by
        rw [hw₀def, div_le_iff₀ (by positivity), e6]
        have : 102.13 * (6 * 0.6664 * T ^ 2) ≤ 102.13 * (6 * c₂ * T ^ 2) := by
          have : 6 * 0.6664 * T ^ 2 ≤ 6 * c₂ * T ^ 2 := by nlinarith [sq_nonneg T]
          linarith
        nlinarith [sq_nonneg T]
      have h2 : Real.log 102.13 ≤ 4.6264 := by
        have := log_le_num (z := 102.13) 4 0.6264 (by norm_num) (by norm_num) (by norm_num [taylor6])
        norm_num at this ⊢; linarith
      exact (Real.log_le_log (by linarith [Real.exp_pos 1]) h1).trans h2
    have hw0 : 0 < w := by linarith
    have hw₀0 : 0 < w₀ := by linarith
    have e1 : T ^ 3 / q * Real.log w = D / c₂ * (Real.log w / w) := by
      rw [hwdef]; field_simp
    have e2 : D / c₂ * (Real.log w₀ / w₀) = 6 * T ^ 2 * Real.log w₀ := by
      rw [hw₀def]; field_simp
    have key : T ^ 3 / q * logPlus w ≤ 6 * T ^ 2 * 4.6264 := by
      rw [hlog, e1]
      calc D / c₂ * (Real.log w / w) ≤ D / c₂ * (Real.log w₀ / w₀) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 6 * T ^ 2 * Real.log w₀ := e2
        _ ≤ _ := by gcongr
    have key0 : 0 ≤ T ^ 3 / q * logPlus w := mul_nonneg (by positivity) (logPlus_nonneg _)
    calc 3 * c₁ / 2 * (T ^ 3 / q) * Real.log D * logPlus w
        = 3 * c₁ / 2 * Real.log D * (T ^ 3 / q * logPlus w) := by ring
      _ ≤ 3 * 1.000378 / 2 * (2 * L + 6.0122) * (6 * T ^ 2 * 4.6264) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg T, mul_nonneg hL0 (sq_nonneg T)]
  -- `(2|η'|/π) q max(1, log(…)) log⁺(q/2)`.
  have tC : 2 * eta2'L1 / π * q * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * T ^ 3))) *
      logPlus (q / 2) ≤ 0.020232 * L ^ 2 * T ^ 2 := by
    have hmax : max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * T ^ 3))) ≤ L := by
      refine max_le (by linarith) ?_
      have he3 : rexp 3 ≤ 20.1 := by
        calc rexp 3 = rexp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
          _ ≤ 20.1 := by norm_num
      have harg : c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * T ^ 3) ≤ T := by
        rw [div_le_iff₀ (by positivity)]
        have hq2 : (q : ℝ) ^ 2 ≤ T ^ 4 / 121801 := by
          rw [le_div_iff₀ (by norm_num)]; nlinarith
        have : c₀ * rexp 3 * q ^ 2 ≤ 32 * 20.1 * (T ^ 4 / 121801) := by
          have : c₀ ≤ 32 := by norm_num [c₀]
          gcongr
        have : (5.5 : ℝ) ≤ eta2'L1 := by unfold eta2'L1; have := Real.log_two_gt_d9; linarith
        have : T * (4 * π * eta2'L1 * T ^ 3) ≥ T * (4 * 3.1415 * 5.5 * T ^ 3) := by gcongr
        nlinarith [pow_pos hT0 4]
      have hpos : 0 < c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * T ^ 3) := by
        have : (0 : ℝ) < c₀ := by norm_num [c₀]
        positivity
      exact Real.log_le_log hpos harg
    have hm0 : 0 ≤ max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * T ^ 3))) :=
      le_trans zero_le_one (le_max_left _ _)
    have hlp : logPlus (q / 2) ≤ 2 * L := by
      unfold logPlus
      refine max_le ?_ (by linarith)
      have h1 : (q : ℝ) / 2 ≤ T ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hη' : 2 * eta2'L1 / π ≤ 3.5304 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    calc 2 * eta2'L1 / π * q * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * T ^ 3))) *
          logPlus (q / 2)
        ≤ 3.5304 * (T ^ 2 / 349) * L * (2 * L) := by
          have : 0 ≤ logPlus (q / 2) := logPlus_nonneg _
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg T)]
  -- the `√x` terms.
  have hsx : √(2 * T ^ 3 / c₂) ≤ 1.7325 * (T * √T) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, sq (√T), hss, div_le_iff₀ (by linarith)]
    nlinarith [pow_pos hT0 3]
  have tD : 3 * c₁ / 2 * √(2 * T ^ 3 / c₂) * (Real.log (3 * √(c₂ * T ^ 3 / 2)) + 1) ≤
      (0.0016 * L + 0.00165) * T ^ 2 := by
    have hl : Real.log (3 * √(c₂ * T ^ 3 / 2)) ≤ 1.5 * L + 0.554 := by
      have h1 : 3 * √(c₂ * T ^ 3 / 2) ≤ 1.739 * (T * √T) := by
        have : √(c₂ * T ^ 3 / 2) ≤ 0.57966 * (T * √T) := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, sq (√T), hss]
          nlinarith [pow_pos hT0 3]
        have : 0 ≤ T * √T := by positivity
        linarith
      have h2 : Real.log (1.739 * (T * √T)) = Real.log 1.739 + 1.5 * L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hT0.ne' (by positivity),
          Real.log_sqrt hT0.le]; ring
      have h3 : Real.log 1.739 ≤ 0.554 := by
        have := log_le_num (z := 1.739) 0 0.554 (by norm_num) (by norm_num) (by norm_num [taylor6])
        norm_num at this ⊢; linarith
      have := Real.log_le_log (by positivity) h1
      linarith
    have hl0 : 0 ≤ Real.log (3 * √(c₂ * T ^ 3 / 2)) + 1 := by
      have : 0 ≤ Real.log (3 * √(c₂ * T ^ 3 / 2)) := Real.log_nonneg (by
        have : 1 ≤ √(c₂ * T ^ 3 / 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [pow_pos hT0 3]
        linarith)
      linarith
    calc 3 * c₁ / 2 * √(2 * T ^ 3 / c₂) * (Real.log (3 * √(c₂ * T ^ 3 / 2)) + 1)
        ≤ 3 * 1.000378 / 2 * (1.7325 * (T * √T)) * (1.5 * L + 0.554 + 1) := by gcongr
      _ ≤ _ := by
          have : T * √T * 2449 ≤ T ^ 2 := by nlinarith
          nlinarith
  have tE : 2 * √c₀ / π * √(2 * c₂ * T ^ 3) * (2 + 12 * Real.log (5 * D)) + 5 * c₀ / (6 * π ^ 2) ≤
      (0.04092 * L + 0.1595) * T ^ 2 := by
    have hk : 2 * √c₀ / π ≤ 3.6015 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hsx2 : √(2 * c₂ * T ^ 3) ≤ 1.15932 * (T * √T) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, sq (√T), hss]
      nlinarith [pow_pos hT0 3]
    have hl5 : Real.log (5 * D) ≤ 2 * L + 7.6217 := by
      rw [Real.log_mul (by norm_num) hD0.ne']
      have := log_le_num (z := 5) 1 0.6095 (by norm_num) (by norm_num) (by norm_num [taylor6])
      norm_num at this; linarith
    have hl50 : 0 ≤ Real.log (5 * D) := Real.log_nonneg (by nlinarith)
    have h5c : 5 * c₀ / (6 * π ^ 2) ≤ 2.71 := by
      have : c₀ = 32 := rfl
      rw [this, div_le_iff₀ (by positivity)]; nlinarith
    calc 2 * √c₀ / π * √(2 * c₂ * T ^ 3) * (2 + 12 * Real.log (5 * D)) + 5 * c₀ / (6 * π ^ 2)
        ≤ 3.6015 * (1.15932 * (T * √T)) * (2 + 12 * (2 * L + 7.6217)) + 2.71 := by gcongr
      _ ≤ _ := by
          have : T * √T * 2449 ≤ T ^ 2 := by nlinarith
          have : 2.71 ≤ 0.0001 * T ^ 2 := by nlinarith
          nlinarith
  linarith [mul_nonneg (sq_nonneg L) (sq_nonneg T), mul_nonneg hL0 (sq_nonneg T), sq_nonneg T]

variable [Fact TernaryGoldbach.PlattGRH] in
/-- **`S_{I,2}` at the second parameters**: `≤ (0.031 L² + 3185.8 L + 8455.3) T²`. -/
theorem typeI2_second {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hc : SecondCase T δ q) :
    ‖typeI2 α (T ^ 3) (U2 T) (V2 T)‖ ≤
      (0.031 * Real.log T ^ 2 + 3185.8 * Real.log T + 8455.3) * T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hL := fifteen_six_le_log hT
  have hL0 : 0 ≤ Real.log T := by linarith
  have hU' := U2_ge' hT
  have hV' := V2_ge' hT
  obtain ⟨hD1, -, -⟩ := D2_facts hT
  have key := lemma_4_2_4 h (two_e_le_Q2 hT) (by nlinarith) (by linarith) (by linarith)
    (by nlinarith) (U := U2 T) (V := V2 T)
  have h50 := b450_second hT h hc
  rcases le_or_gt |δ| (1 / (2 * c₂)) with hδ | hδ
  · -- `|δ| ≤ 1/2c₂`: necessarily case (a).
    have hca : T / 6 < q := by
      rcases hc with hc | ⟨-, hδ8, -⟩
      · exact hc
      · exfalso
        obtain ⟨hc2a, -⟩ := g4_c₂_bounds
        have : 1 / (2 * c₂) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
    have h51 := b451_second hT hca h.2.2.2.2
    refine (key.1 (Or.inl hδ)).trans ?_
    nlinarith [mul_nonneg (sq_nonneg (Real.log T)) (sq_nonneg T), mul_nonneg hL0 (sq_nonneg T)]
  · have h52 := b452_second hT h hc hδ.le
    refine (key.2 hδ.le 0.01 (by norm_num) (by norm_num)).trans ?_
    nlinarith [mul_nonneg (sq_nonneg (Real.log T)) (sq_nonneg T), mul_nonneg hL0 (sq_nonneg T)]

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius] in
/-- **Type I at the second parameters**: `|S_{I,1}| + |S_{I,2}| ≤ (0.0717 L² + 3199.9 L + 8471.0) T²`. -/
theorem typeI_second {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hc : SecondCase T δ q) :
    ‖typeILog α (T ^ 3) (U2 T)‖ + ‖typeI2 α (T ^ 3) (U2 T) (V2 T)‖ ≤
      (0.0717 * Real.log T ^ 2 + 3199.9 * Real.log T + 8471.0) * T ^ 2 := by
  have h1 := typeI1_second hT h hc
  have h2 := typeI2_second hT h hc
  have hL0 : 0 ≤ Real.log T := by linarith [fifteen_six_le_log hT]
  nlinarith [mul_nonneg (sq_nonneg (Real.log T)) (sq_nonneg T), mul_nonneg hL0 (sq_nonneg T), sq_nonneg T]

end TernaryGoldbach.MinorArcs


