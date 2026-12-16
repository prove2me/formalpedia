-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeII_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T01:59:03.502585+00:00
-- url     : https://prove2.me/submissions/1863bdb1-2800-45f4-afba-60acc752b1ae

import Mathlib
import Definitions.hex_31.hex_c1.Def_BridgeMats2GammaPub
import Theorems.hex_75.hex_b4.Thm_Helfgott_typeII_a1_S_gamma
import Theorems.hex_9e.hex_de.Thm_Helfgott_typeII_a2_S_gamma
import Theorems.hex_ca.hex_97.Thm_Helfgott_typeII_b_S_gamma
import Theorems.hex_ea.hex_13.Thm_Helfgott_a1_numeric_cert_S_gamma
import Theorems.hex_f2.hex_55.Thm_Helfgott_b_numeric_cert_S_gamma
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs
set_option maxHeartbeats 8000000

theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖Helfgott.typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  let T : ℝ := z ^ (1 / 3 : ℝ)
  have hz0 : 0 ≤ z := by linarith
  have hT3 : T ^ 3 = z := by
    dsimp [T]
    have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (3 : ℝ))
    rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at h
    simpa using h.symm
  have hT0 : 0 < T := by
    dsimp [T]; exact Real.rpow_pos_of_pos (by linarith) _
  have hT6 : 6e6 ≤ T := by
    dsimp [T]
    have hT3le : (6e6 : ℝ) ^ 3 ≤ z := by
      have : (6e6 : ℝ) ^ 3 ≤ 2.16e20 := by norm_num
      linarith
    have h6pos : 0 < (6e6 : ℝ) := by norm_num
    have hzr : 0 < z := by linarith
    have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (6e6 : ℝ) ^ 3) hT3le (by norm_num : 0 ≤ (1 / 3 : ℝ))
    have h6cube : ((6e6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 6e6 := by
      have := (Real.rpow_mul (by norm_num : 0 ≤ (6e6 : ℝ)) (3 : ℝ) (1 / 3 : ℝ))
      rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at this
      simpa using this.symm
    rwa [h6cube] at h
  obtain ⟨θ, hθ⟩ := Quot.exists_rep α
  have hθadd : (θ + θ : AddCircle (1 : ℝ)) = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hθ.symm] at happrox
    exact happrox
  have hk : ∃ k : ℤ, 2 * θ - ((a : ℝ) / (q : ℝ) + δ / z) = k := by
    have h' := (QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples (1 : ℝ))).mp hθadd
    rw [AddSubgroup.mem_zmultiples_iff] at h'
    rcases h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [zsmul_eq_mul, two_mul] using hk.symm
  have hδz : δ / z = δ / (T ^ 3) := by rw [hT3]
  have hApprox : Approx2 θ (T ^ 3) δ a q (Q2 T) := by
    refine ⟨hq1, hcop, ?_, ?_, ?_⟩
    · rcases hk with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hδz' : δ / (T ^ 3) = δ / z := hδz.symm
      rw [hδz']
      linarith
    · rw [hT3]
      have hz23 : z ^ (2 / 3 : ℝ) = T ^ 2 := by
        dsimp [T]
        have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (2 : ℝ))
        rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] at h
        simpa using h
      rw [show Q2 T = z ^ (2 / 3 : ℝ) / 349 by unfold Q2; rw [hz23]]
      exact hδ
    · have hz23 : z ^ (2 / 3 : ℝ) = T ^ 2 := by
        dsimp [T]
        have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (2 : ℝ))
        rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] at h
        simpa using h
      have hQ2 : Q2 T = z ^ (2 / 3 : ℝ) / 349 := by
        unfold Q2; rw [hz23]
      rw [hQ2]
      exact hqQ
  have hU : Nat.floor (1225 * T) = U2 T := by dsimp [U2]
  have hV : Nat.floor (T / 3) = V2 T := by dsimp [V2]
  have hT3c : (T ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = T := by
    have hm := Real.rpow_mul (le_of_lt hT0) (3 : ℝ) (1 / 3 : ℝ)
    rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hm
    simpa [Real.rpow_natCast] using hm.symm
  have hαθ : α = (θ : AddCircle (1 : ℝ)) := hθ.symm
  have hUc : Nat.floor (1225 * T) = U2 T := hU
  have hVc : Nat.floor (T / 3) = V2 T := hV
  rw [hαθ] at ⊢
  rw [← hT3] at ⊢
  rw [hT3c] at ⊢
  rw [hUc] at ⊢
  rw [hVc] at ⊢
  have hL : 15.6 ≤ Real.log T := TernaryGoldbach.MinorArcs.fifteen_six_le_log hT6
  have hscale : 0 ≤ (T ^ 2 * √T) := by positivity
  have hTdef : T = z ^ (1 / 3 : ℝ) := by dsimp [T]
  rcases hcase with hqa | hB
  · have hqaT : T / 6 < (q : ℝ) := by rw [hTdef]; exact hqa
    by_cases h16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T
    · have key := Helfgott.typeII_a1_S_gamma hT6 hApprox hqaT h16
      have hn := Helfgott.a1_numeric_cert_S_gamma hL
      have hn2 := mul_le_mul_of_nonneg_right hn hscale
      exact key.trans hn2
    · have h16' : T ^ 3 / U2 T < 16 * (q : ℝ) := lt_of_not_ge h16
      exact Helfgott.typeII_a2_S_gamma hT6 hApprox h16'
  · have hqT : (q : ℝ) ≤ T / 6 := by rw [hTdef]; exact hB.1
    have hδ8 : 8 < |δ| := hB.2.1
    have hδqT : 8 * (T / 6) < |δ| * (q : ℝ) := by rw [hTdef]; exact hB.2.2
    have key := Helfgott.typeII_b_S_gamma hT6 hApprox hqT hδ8 hδqT
    have hn := Helfgott.b_numeric_cert_S_gamma hL
    have hn2 := mul_le_mul_of_nonneg_right hn hscale
    exact key.trans hn2
