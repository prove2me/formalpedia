-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_phi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:33:28.903027+00:00
-- url     : https://prove2.me/submissions/2a1e3d7a-f9cb-4f51-812b-34a0a82825b4

import Mathlib

namespace OfflineStochMatch.Attenuation.PhiProof

open intervalIntegral

noncomputable def J (k : ℕ) (c : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, v ^ k * Real.exp (-(v * c))

lemma J_zero (c : ℝ) : c * J 0 c = 1 - Real.exp (-c) := by
  unfold J
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => -Real.exp (-(v * c))) (c * (x ^ 0 * Real.exp (-(x * c)))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * c)) (-c) x := by
      simpa using ((hasDerivAt_id' x).mul_const c).fun_neg
    exact (h1.exp).fun_neg.congr_deriv (by ring)
  have hi : IntervalIntegrable (fun x : ℝ => c * (x ^ 0 * Real.exp (-(x * c)))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]; simp; ring

lemma J_succ (c : ℝ) (k : ℕ) : ((k : ℝ) + 1) * J k c - c * J (k + 1) c = Real.exp (-c) := by
  unfold J
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v ^ (k + 1) * Real.exp (-(v * c)))
        (((k : ℝ) + 1) * (x ^ k * Real.exp (-(x * c))) - c * (x ^ (k + 1) * Real.exp (-(x * c)))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * c)) (-c) x := by
      simpa using ((hasDerivAt_id' x).mul_const c).fun_neg
    have h2 := hasDerivAt_pow (k + 1) x
    exact (h2.fun_mul h1.exp).congr_deriv (by push_cast; ring)
  have hi1 : IntervalIntegrable (fun x : ℝ => ((k : ℝ) + 1) * (x ^ k * Real.exp (-(x * c))))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun x : ℝ => c * (x ^ (k + 1) * Real.exp (-(x * c))))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at this
  rw [this]; simp

lemma J_nonneg (k : ℕ) (c : ℝ) : 0 ≤ J k c := by
  unfold J
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv; have := hv.1; positivity

lemma J_anti (k : ℕ) {c1 c2 : ℝ} (h : c1 ≤ c2) : J k c2 ≤ J k c1 := by
  unfold J
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hv.1 k)
  apply Real.exp_le_exp.2; nlinarith [hv.1]


lemma J_le_succ (k : ℕ) (K : ℝ) : J (k + 1) K ≤ J k K := by
  unfold J
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro v hv
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [pow_succ]
  have := pow_nonneg hv.1 k
  nlinarith [hv.2]

lemma J0_pos (K : ℝ) : 0 < J 0 K := by
  unfold J
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable; fun_prop
  · intro v _; simp only [pow_zero, one_mul]; exact Real.exp_pos _
  · norm_num

lemma J_at_zero (k : ℕ) : J k 0 = 1 / ((k : ℝ) + 1) := by
  unfold J; simp [integral_pow]

lemma J_pt (K El Eu : ℝ) (hK : 0 < K) (hl : El ≤ Real.exp (-K)) (hu : Real.exp (-K) ≤ Eu) :
    (1 - Eu) / K ≤ J 0 K ∧ J 0 K ≤ (1 - El) / K ∧
    (1 - Eu - K * Eu) / K ^ 2 ≤ J 1 K ∧ J 1 K ≤ (1 - El - K * El) / K ^ 2 ∧
    (2 - 2 * Eu - 2 * K * Eu - K ^ 2 * Eu) / K ^ 3 ≤ J 2 K ∧
    J 2 K ≤ (2 - 2 * El - 2 * K * El - K ^ 2 * El) / K ^ 3 := by
  have h0 := J_zero K
  have h1 := J_succ K 0
  have h2 := J_succ K 1
  simp only [Nat.cast_zero, zero_add, one_mul] at h1
  norm_num at h2
  have hj1 : K * J 1 K = J 0 K - Real.exp (-K) := by linarith
  have hj2 : K * J 2 K = 2 * J 1 K - Real.exp (-K) := by linarith
  have e0 : J 0 K = (1 - Real.exp (-K)) / K := by field_simp; linarith
  have e1 : J 1 K = (1 - Real.exp (-K) - K * Real.exp (-K)) / K ^ 2 := by
    field_simp; linear_combination K * hj1 + h0
  have e2 : J 2 K = (2 - 2 * Real.exp (-K) - 2 * K * Real.exp (-K) - K ^ 2 * Real.exp (-K)) / K ^ 3 := by
    field_simp; linear_combination K ^ 2 * hj2 + 2 * K * hj1 + 2 * h0
  have hk1 := mul_le_mul_of_nonneg_left hu hK.le
  have hk2 := mul_le_mul_of_nonneg_left hl hK.le
  have hk3 := mul_le_mul_of_nonneg_left hu (sq_nonneg K)
  have hk4 := mul_le_mul_of_nonneg_left hl (sq_nonneg K)
  rw [e0, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> nlinarith

noncomputable def Dfun (R K : ℝ) : ℝ :=
  4 * ((J 0 K + J 1 K) / 2) * (J 1 K - 3 / 2 * R * J 2 K) - ((R - 2) * J 1 K + R * J 2 K / 2) ^ 2

lemma D_box (R K j0l j1l j2l j1u j2u Rlo Rhi : ℝ)
    (h0 : j0l ≤ J 0 K) (h1 : j1l ≤ J 1 K) (h1u : J 1 K ≤ j1u) (h2 : j2l ≤ J 2 K) (h2u : J 2 K ≤ j2u)
    (hRlo : Rlo ≤ R) (hRhi : R ≤ Rhi) (hRlo0 : 0 ≤ Rlo) (hRhi1 : Rhi ≤ 1) (hj2l : 0 ≤ j2l)
    (hal : 0 ≤ j0l + j1l) (hga : 0 ≤ j1l - 3 / 2 * Rhi * j2u) (hbm : 0 ≤ (2 - Rlo) * j1u - Rlo * j2l / 2)
    (hnum : ((2 - Rlo) * j1u - Rlo * j2l / 2) ^ 2 ≤ 4 * ((j0l + j1l) / 2) * (j1l - 3 / 2 * Rhi * j2u)) :
    0 ≤ Dfun R K := by
  unfold Dfun
  have hJ2 := J_nonneg 2 K
  have hJ1 := J_nonneg 1 K
  have h21 := J_le_succ 1 K
  have hR0 : 0 ≤ R := le_trans hRlo0 hRlo
  have hα : (j0l + j1l) / 2 ≤ (J 0 K + J 1 K) / 2 := by linarith
  have hγ : j1l - 3 / 2 * Rhi * j2u ≤ J 1 K - 3 / 2 * R * J 2 K := by
    have : R * J 2 K ≤ Rhi * j2u := mul_le_mul hRhi h2u hJ2 (by linarith)
    linarith
  have hprod : 4 * ((j0l + j1l) / 2) * (j1l - 3 / 2 * Rhi * j2u)
      ≤ 4 * ((J 0 K + J 1 K) / 2) * (J 1 K - 3 / 2 * R * J 2 K) := by
    have := mul_le_mul hα hγ hga (by linarith)
    linarith
  have hβu : (R - 2) * J 1 K + R * J 2 K / 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h21 hR0]
  have hβl : -((2 - Rlo) * j1u - Rlo * j2l / 2) ≤ (R - 2) * J 1 K + R * J 2 K / 2 := by
    have a1 : (2 - R) * J 1 K ≤ (2 - Rlo) * j1u := mul_le_mul (by linarith) h1u hJ1 (by linarith)
    have a2 : Rlo * j2l ≤ R * J 2 K := mul_le_mul hRlo h2 hj2l hR0
    linarith
  have hsq : ((R - 2) * J 1 K + R * J 2 K / 2) ^ 2 ≤ ((2 - Rlo) * j1u - Rlo * j2l / 2) ^ 2 := by
    nlinarith
  linarith

lemma D_chord (K R R1 R2 : ℝ) (h1 : R1 ≤ R) (h2 : R ≤ R2) (hD1 : 0 ≤ Dfun R1 K)
    (hD2 : 0 ≤ Dfun R2 K) : 0 ≤ Dfun R K := by
  rcases (sub_nonneg.2 (h1.trans h2)).lt_or_eq with hlt | heq
  · have hid : Dfun R K * (R2 - R1) = (R2 - R) * Dfun R1 K + (R - R1) * Dfun R2 K
        + (J 1 K + J 2 K / 2) ^ 2 * (R - R1) * (R2 - R) * (R2 - R1) := by unfold Dfun; ring
    have : 0 ≤ Dfun R K * (R2 - R1) := by
      rw [hid]
      have := mul_nonneg (sub_nonneg.2 h2) hD1
      have := mul_nonneg (sub_nonneg.2 h1) hD2
      have := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (J 1 K + J 2 K / 2))
        (sub_nonneg.2 h1)) (sub_nonneg.2 h2)) hlt.le
      linarith
    exact nonneg_of_mul_nonneg_left this hlt
  · have : R = R1 := by linarith
    rw [this]; exact hD1

lemma D_zero (K : ℝ) : 0 ≤ Dfun 0 K := by
  unfold Dfun
  have h10 := J_le_succ 0 K
  have h1 := J_nonneg 1 K
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h10)]

lemma P_0_1 : (1:ℝ) ≤ J 0 (0:ℝ) ∧ J 0 (0:ℝ) ≤ (1:ℝ) ∧ (1/2:ℝ) ≤ J 1 (0:ℝ) ∧
    J 1 (0:ℝ) ≤ (1/2:ℝ) ∧ (1/3:ℝ) ≤ J 2 (0:ℝ) ∧ J 2 (0:ℝ) ≤ (1/3:ℝ) := by
  have h0 := J_at_zero 0; have h1 := J_at_zero 1; have h2 := J_at_zero 2
  norm_num at h0 h1 h2
  rw [h0, h1, h2]; norm_num

lemma E_1_10 : (452418709017/500000000000:ℝ) ≤ Real.exp (-(1/10:ℝ)) ∧ Real.exp (-(1/10:ℝ)) ≤ (904837418037/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(1/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (1902458849/2000000000:ℝ) ≤ Real.exp (-(1/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(1/20:ℝ)) ≤ (951229424501/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(1/10:ℝ)) = Real.exp (-(1/20:ℝ)) * Real.exp (-(1/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(1/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_1_10 : (95162581963/100000000000:ℝ) ≤ J 0 (1/10:ℝ) ∧ J 0 (1/10:ℝ) ≤ (47581290983/50000000000:ℝ) ∧ (46788401593/100000000000:ℝ) ≤ J 1 (1/10:ℝ) ∧
    J 1 (1/10:ℝ) ≤ (23394200813/50000000000:ℝ) ∧ (30930613823/100000000000:ℝ) ≤ J 2 (1/10:ℝ) ∧ J 2 (1/10:ℝ) ≤ (15465307243/50000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_1_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (1/10:ℝ) (452418709017/500000000000:ℝ) (904837418037/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_1_5 : (204682688269/250000000000:ℝ) ≤ Real.exp (-(1/5:ℝ)) ∧ Real.exp (-(1/5:ℝ)) ≤ (818730753079/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(1/10:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (180967483607/200000000000:ℝ) ≤ Real.exp (-(1/10:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(1/10:ℝ)) ≤ (226209354509/250000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(1/5:ℝ)) = Real.exp (-(1/10:ℝ)) * Real.exp (-(1/10:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(1/10:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_1_5 : (181269246921/200000000000:ℝ) ≤ J 0 (1/5:ℝ) ∧ J 0 (1/5:ℝ) ≤ (45317311731/50000000000:ℝ) ∧ (43807740763/100000000000:ℝ) ≤ J 1 (1/5:ℝ) ∧
    J 1 (1/5:ℝ) ≤ (10951935193/25000000000:ℝ) ∧ (57424062181/200000000000:ℝ) ≤ J 2 (1/5:ℝ) ∧ J 2 (1/5:ℝ) ≤ (14356015591/50000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_1_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (1/5:ℝ) (204682688269/250000000000:ℝ) (818730753079/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_3_10 : (740818220681/1000000000000:ℝ) ≤ Real.exp (-(3/10:ℝ)) ∧ Real.exp (-(3/10:ℝ)) ≤ (185204555171/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(3/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (34428319057/40000000000:ℝ) ≤ Real.exp (-(3/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(3/20:ℝ)) ≤ (430353988213/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(3/10:ℝ)) = Real.exp (-(3/20:ℝ)) * Real.exp (-(3/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(3/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_3_10 : (431969632193/500000000000:ℝ) ≤ J 0 (3/10:ℝ) ∧ J 0 (3/10:ℝ) ≤ (863939264397/1000000000000:ℝ) ∧ (12825108719/31250000000:ℝ) ≤ J 1 (3/10:ℝ) ∧
    J 1 (3/10:ℝ) ≤ (410403479053/1000000000000:ℝ) ∧ (53325824889/200000000000:ℝ) ≤ J 2 (3/10:ℝ) ∧ J 2 (3/10:ℝ) ≤ (53325824949/200000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_3_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (3/10:ℝ) (740818220681/1000000000000:ℝ) (185204555171/250000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_2_5 : (335160023017/500000000000:ℝ) ≤ Real.exp (-(2/5:ℝ)) ∧ Real.exp (-(2/5:ℝ)) ≤ (670320046041/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(1/5:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (818730753077/1000000000000:ℝ) ≤ Real.exp (-(1/5:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(1/5:ℝ)) ≤ (818730753081/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(2/5:ℝ)) = Real.exp (-(1/5:ℝ)) * Real.exp (-(1/5:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(1/5:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_2_5 : (824199884897/1000000000000:ℝ) ≤ J 0 (2/5:ℝ) ∧ J 0 (2/5:ℝ) ≤ (164839976983/200000000000:ℝ) ∧ (384699597141/1000000000000:ℝ) ≤ J 1 (2/5:ℝ) ∧
    J 1 (2/5:ℝ) ≤ (384699597203/1000000000000:ℝ) ∧ (247697870603/1000000000000:ℝ) ≤ J 2 (2/5:ℝ) ∧ J 2 (2/5:ℝ) ≤ (15481116933/62500000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_2_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (2/5:ℝ) (335160023017/500000000000:ℝ) (670320046041/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_1_2 : (151632664927/250000000000:ℝ) ≤ Real.exp (-(1/2:ℝ)) ∧ Real.exp (-(1/2:ℝ)) ≤ (151632664937/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(1/4:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (778800783069/1000000000000:ℝ) ≤ Real.exp (-(1/4:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(1/4:ℝ)) ≤ (389400391547/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(1/2:ℝ)) = Real.exp (-(1/4:ℝ)) * Real.exp (-(1/4:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(1/4:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_1_2 : (98367335063/125000000000:ℝ) ≤ J 0 (1/2:ℝ) ∧ J 0 (1/2:ℝ) ≤ (98367335073/125000000000:ℝ) ∧ (45102005189/125000000000:ℝ) ≤ J 1 (1/2:ℝ) ∧
    J 1 (1/2:ℝ) ≤ (45102005219/125000000000:ℝ) ∧ (28775355819/125000000000:ℝ) ≤ J 2 (1/2:ℝ) ∧ J 2 (1/2:ℝ) ≤ (28775355949/125000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_1_2
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (1/2:ℝ) (151632664927/250000000000:ℝ) (151632664937/250000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_3_5 : (274405818041/500000000000:ℝ) ≤ Real.exp (-(3/5:ℝ)) ∧ Real.exp (-(3/5:ℝ)) ≤ (274405818131/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(3/10:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (370409110337/500000000000:ℝ) ≤ Real.exp (-(3/10:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(3/10:ℝ)) ≤ (148163644159/200000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(3/5:ℝ)) = Real.exp (-(3/10:ℝ)) * Real.exp (-(3/10:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(3/10:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_3_5 : (75198060623/100000000000:ℝ) ≤ J 0 (3/5:ℝ) ∧ J 0 (3/5:ℝ) ≤ (75198060653/100000000000:ℝ) ∧ (169307474973/500000000000:ℝ) ≤ J 1 (3/5:ℝ) ∧
    J 1 (3/5:ℝ) ≤ (338614950747/1000000000000:ℝ) ∧ (42806087877/200000000000:ℝ) ≤ J 2 (3/5:ℝ) ∧ J 2 (3/5:ℝ) ≤ (214030442353/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_3_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (3/5:ℝ) (274405818041/500000000000:ℝ) (274405818131/500000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_7_10 : (248292651873/500000000000:ℝ) ≤ Real.exp (-(7/10:ℝ)) ∧ Real.exp (-(7/10:ℝ)) ≤ (124146326107/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(7/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (704688089687/1000000000000:ℝ) ≤ Real.exp (-(7/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(7/20:ℝ)) ≤ (70468809017/100000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(7/10:ℝ)) = Real.exp (-(7/20:ℝ)) * Real.exp (-(7/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(7/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_7_10 : (719163850817/1000000000000:ℝ) ≤ J 0 (7/10:ℝ) ∧ J 0 (7/10:ℝ) ≤ (44947740737/62500000000:ℝ) ∧ (19873084499/62500000000:ℝ) ≤ J 1 (7/10:ℝ) ∧
    J 1 (7/10:ℝ) ≤ (317969354351/1000000000000:ℝ) ∧ (99538142529/500000000000:ℝ) ≤ J 2 (7/10:ℝ) ∧ J 2 (7/10:ℝ) ≤ (99538146397/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_7_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (7/10:ℝ) (248292651873/500000000000:ℝ) (124146326107/250000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_3_4 : (236183276329/500000000000:ℝ) ≤ Real.exp (-(3/4:ℝ)) ∧ Real.exp (-(3/4:ℝ)) ≤ (94473310779/200000000000:ℝ) := by
  have h := Real.exp_bound (x := -(3/8:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (687289278731/1000000000000:ℝ) ≤ Real.exp (-(3/8:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(3/8:ℝ)) ≤ (68728927963/100000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(3/4:ℝ)) = Real.exp (-(3/8:ℝ)) * Real.exp (-(3/8:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(3/8:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_3_4 : (703511261473/1000000000000:ℝ) ≤ J 0 (3/4:ℝ) ∧ J 0 (3/4:ℝ) ≤ (703511263123/1000000000000:ℝ) ∧ (308192943437/1000000000000:ℝ) ≤ J 1 (3/4:ℝ) ∧
    J 1 (3/4:ℝ) ≤ (308192947287/1000000000000:ℝ) ∧ (192025777307/1000000000000:ℝ) ≤ J 2 (3/4:ℝ) ∧ J 2 (3/4:ℝ) ≤ (9601289461/50000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_3_4
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (3/4:ℝ) (236183276329/500000000000:ℝ) (94473310779/200000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_4_5 : (449328963971/1000000000000:ℝ) ≤ Real.exp (-(4/5:ℝ)) ∧ Real.exp (-(4/5:ℝ)) ≤ (3594631729/8000000000:ℝ) := by
  have h := Real.exp_bound (x := -(2/5:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (670320045927/1000000000000:ℝ) ≤ Real.exp (-(2/5:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(2/5:ℝ)) ≤ (670320047533/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(4/5:ℝ)) = Real.exp (-(2/5:ℝ)) * Real.exp (-(2/5:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(2/5:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_4_5 : (688338792343/1000000000000:ℝ) ≤ J 0 (4/5:ℝ) ∧ J 0 (4/5:ℝ) ≤ (688338795037/1000000000000:ℝ) ∧ (298762282773/1000000000000:ℝ) ≤ J 1 (4/5:ℝ) ∧
    J 1 (4/5:ℝ) ≤ (4668160763/15625000000:ℝ) ∧ (185244499277/1000000000000:ℝ) ≤ J 2 (4/5:ℝ) ∧ J 2 (4/5:ℝ) ≤ (46311129279/250000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_4_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (4/5:ℝ) (449328963971/1000000000000:ℝ) (3594631729/8000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_17_20 : (4274149317/10000000000:ℝ) ≤ Real.exp (-(17/20:ℝ)) ∧ Real.exp (-(17/20:ℝ)) ≤ (106853733831/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(17/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (32688489247/50000000000:ℝ) ≤ Real.exp (-(17/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(17/40:ℝ)) ≤ (653769787711/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(17/20:ℝ)) = Real.exp (-(17/40:ℝ)) * Real.exp (-(17/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(17/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_17_20 : (336814743927/500000000000:ℝ) ≤ J 0 (17/20:ℝ) ∧ J 0 (17/20:ℝ) ≤ (336814746059/500000000000:ℝ) ∧ (289664179447/1000000000000:ℝ) ≤ J 1 (17/20:ℝ) ∧
    J 1 (17/20:ℝ) ≤ (289664188727/1000000000000:ℝ) ∧ (44680418697/250000000000:ℝ) ≤ J 2 (17/20:ℝ) ∧ J 2 (17/20:ℝ) ≤ (178721700887/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_17_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (17/20:ℝ) (4274149317/10000000000:ℝ) (106853733831/250000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_9_10 : (6352650927/15625000000:ℝ) ≤ Real.exp (-(9/10:ℝ)) ∧ Real.exp (-(9/10:ℝ)) ≤ (10164241631/25000000000:ℝ) := by
  have h := Real.exp_bound (x := -(9/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (637628151299/1000000000000:ℝ) ≤ Real.exp (-(9/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(9/20:ℝ)) ≤ (318814077967/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(9/10:ℝ)) = Real.exp (-(9/20:ℝ)) * Real.exp (-(9/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(9/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_9_10 : (329683519311/500000000000:ℝ) ≤ J 0 (9/10:ℝ) ∧ J 0 (9/10:ℝ) ≤ (82420880649/125000000000:ℝ) ∧ (35110746303/125000000000:ℝ) ≤ J 1 (9/10:ℝ) ∧
    J 1 (9/10:ℝ) ≤ (280885984293/1000000000000:ℝ) ∧ (172446972899/1000000000000:ℝ) ≤ J 2 (9/10:ℝ) ∧ J 2 (9/10:ℝ) ≤ (86223505143/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_9_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (9/10:ℝ) (6352650927/15625000000:ℝ) (10164241631/25000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_37_40 : (396531418551/1000000000000:ℝ) ≤ Real.exp (-(37/40:ℝ)) ∧ Real.exp (-(37/40:ℝ)) ≤ (198265713011/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(37/80:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (78713425887/125000000000:ℝ) ≤ Real.exp (-(37/80:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(37/80:ℝ)) ≤ (629707413027/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(37/40:ℝ)) = Real.exp (-(37/80:ℝ)) * Real.exp (-(37/80:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(37/80:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_37_40 : (326199229177/500000000000:ℝ) ≤ J 0 (37/40:ℝ) ∧ J 0 (37/40:ℝ) ≤ (5096863019/7812500000:ℝ) ∧ (276613007927/1000000000000:ℝ) ≤ J 1 (37/40:ℝ) ∧
    J 1 (37/40:ℝ) ≤ (8644157023/31250000000:ℝ) ∧ (6775982263/40000000000:ℝ) ≤ J 2 (37/40:ℝ) ∧ J 2 (37/40:ℝ) ≤ (33879920199/200000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_37_40
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (37/40:ℝ) (396531418551/1000000000000:ℝ) (198265713011/500000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_19_20 : (48342627849/125000000000:ℝ) ≤ Real.exp (-(19/20:ℝ)) ∧ Real.exp (-(19/20:ℝ)) ≤ (38674103217/100000000000:ℝ) := by
  have h := Real.exp_bound (x := -(19/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (621885055933/1000000000000:ℝ) ≤ Real.exp (-(19/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(19/40:ℝ)) ≤ (38867816467/62500000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(19/20:ℝ)) = Real.exp (-(19/40:ℝ)) * Real.exp (-(19/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(19/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_19_20 : (64553575561/100000000000:ℝ) ≤ J 0 (19/20:ℝ) ∧ J 0 (19/20:ℝ) ≤ (645535765483/1000000000000:ℝ) ∧ (136207749179/500000000000:ℝ) ≤ J 1 (19/20:ℝ) ∧
    J 1 (19/20:ℝ) ≤ (136207759311/500000000000:ℝ) ∧ (41602622249/250000000000:ℝ) ≤ J 2 (19/20:ℝ) ∧ J 2 (19/20:ℝ) ≤ (166410541527/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_19_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (19/20:ℝ) (48342627849/125000000000:ℝ) (38674103217/100000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_39_40 : (377192352731/1000000000000:ℝ) ≤ Real.exp (-(39/40:ℝ)) ∧ Real.exp (-(39/40:ℝ)) ≤ (23574522777/62500000000:ℝ) := by
  have h := Real.exp_bound (x := -(39/80:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (614159875547/1000000000000:ℝ) ≤ Real.exp (-(39/80:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(39/80:ℝ)) ≤ (38384992817/62500000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(39/40:ℝ)) = Real.exp (-(39/80:ℝ)) * Real.exp (-(39/80:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(39/80:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_39_40 : (638777062121/1000000000000:ℝ) ≤ J 0 (39/40:ℝ) ∧ J 0 (39/40:ℝ) ≤ (638777074123/1000000000000:ℝ) ∧ (268291997629/1000000000000:ℝ) ≤ J 1 (39/40:ℝ) ∧
    J 1 (39/40:ℝ) ≤ (13414601097/50000000000:ℝ) ∧ (4086964893/25000000000:ℝ) ≤ J 2 (39/40:ℝ) ∧ J 2 (39/40:ℝ) ≤ (40869664397/250000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_39_40
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (39/40:ℝ) (377192352731/1000000000000:ℝ) (23574522777/62500000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_79_80 : (74501358793/200000000000:ℝ) ≤ Real.exp (-(79/80:ℝ)) ∧ Real.exp (-(79/80:ℝ)) ≤ (93126701751/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(79/160:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (122066669319/200000000000:ℝ) ≤ Real.exp (-(79/160:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(79/160:ℝ)) ≤ (152583339319/250000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(79/80:ℝ)) = Real.exp (-(79/160:ℝ)) * Real.exp (-(79/160:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(79/160:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_79_80 : (317718072403/500000000000:ℝ) ≤ J 0 (79/80:ℝ) ∧ J 0 (79/80:ℝ) ≤ (635436158011/1000000000000:ℝ) ∧ (266257557267/1000000000000:ℝ) ≤ J 1 (79/80:ℝ) ∧
    J 1 (79/80:ℝ) ≤ (66564395961/250000000000:ℝ) ∧ (81016864573/500000000000:ℝ) ≤ J 2 (79/80:ℝ) ∧ J 2 (79/80:ℝ) ≤ (81016898087/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_79_80
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (79/80:ℝ) (74501358793/200000000000:ℝ) (93126701751/250000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_1_1 : (367879440133/1000000000000:ℝ) ≤ Real.exp (-(1:ℝ)) ∧ Real.exp (-(1:ℝ)) ≤ (367879454643/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(1/2:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (606530658857/1000000000000:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(1/2:ℝ)) ≤ (303265335409/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(1:ℝ)) = Real.exp (-(1/2:ℝ)) * Real.exp (-(1/2:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(1/2:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_1_1 : (632120545357/1000000000000:ℝ) ≤ J 0 (1:ℝ) ∧ J 0 (1:ℝ) ≤ (632120559867/1000000000000:ℝ) ∧ (264241090713/1000000000000:ℝ) ≤ J 1 (1:ℝ) ∧
    J 1 (1:ℝ) ≤ (132120559867/500000000000:ℝ) ∧ (32120545357/200000000000:ℝ) ≤ J 2 (1:ℝ) ∧ J 2 (1:ℝ) ≤ (32120559867/200000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_1_1
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (1:ℝ) (367879440133/1000000000000:ℝ) (367879454643/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_81_80 : (363309568201/1000000000000:ℝ) ≤ Real.exp (-(81/80:ℝ)) ∧ Real.exp (-(81/80:ℝ)) ≤ (363309584327/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(81/160:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (60275166379/100000000000:ℝ) ≤ Real.exp (-(81/160:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(81/160:ℝ)) ≤ (301375838583/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(81/80:ℝ)) = Real.exp (-(81/160:ℝ)) * Real.exp (-(81/160:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(81/160:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_81_80 : (62883004017/100000000000:ℝ) ≤ J 0 (81/80:ℝ) ∧ J 0 (81/80:ℝ) ≤ (314415028049/500000000000:ℝ) ∧ (65560606381/250000000000:ℝ) ≤ J 1 (81/80:ℝ) ∧
    J 1 (81/80:ℝ) ≤ (262242457183/1000000000000:ℝ) ∧ (79592724307/500000000000:ℝ) ≤ J 2 (81/80:ℝ) ∧ J 2 (81/80:ℝ) ≤ (6367421083/40000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_81_80
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (81/80:ℝ) (363309568201/1000000000000:ℝ) (363309584327/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_41_40 : (89699116029/250000000000:ℝ) ≤ Real.exp (-(41/40:ℝ)) ∧ Real.exp (-(41/40:ℝ)) ≤ (358796482013/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(41/80:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (23959848551/40000000000:ℝ) ≤ Real.exp (-(41/80:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(41/80:ℝ)) ≤ (598996228713/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(41/40:ℝ)) = Real.exp (-(41/80:ℝ)) * Real.exp (-(41/80:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(41/80:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_41_40 : (39097775487/62500000000:ℝ) ≤ J 0 (41/40:ℝ) ∧ J 0 (41/40:ℝ) ≤ (625564425253/1000000000000:ℝ) ∧ (65065347751/250000000000:ℝ) ≤ J 1 (41/40:ℝ) ∧
    J 1 (41/40:ℝ) ≤ (520522851/2000000000:ℝ) ∧ (39445439023/250000000000:ℝ) ≤ J 2 (41/40:ℝ) ∧ J 2 (41/40:ℝ) ≤ (157781840861/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_41_40
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (41/40:ℝ) (89699116029/250000000000:ℝ) (358796482013/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_21_20 : (349937747517/1000000000000:ℝ) ≤ Real.exp (-(21/20:ℝ)) ∧ Real.exp (-(21/20:ℝ)) ≤ (341736103/976562500:ℝ) := by
  have h := Real.exp_bound (x := -(21/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (29577768151/50000000000:ℝ) ≤ Real.exp (-(21/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(21/40:ℝ)) ≤ (73944422697/125000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(21/20:ℝ)) = Real.exp (-(21/40:ℝ)) * Real.exp (-(21/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(21/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_21_20 : (619106886217/1000000000000:ℝ) ≤ J 0 (21/20:ℝ) ∧ J 0 (21/20:ℝ) ≤ (619106907127/1000000000000:ℝ) ∧ (256351539757/1000000000000:ℝ) ≤ J 1 (21/20:ℝ) ∧
    J 1 (21/20:ℝ) ≤ (256351580581/1000000000000:ℝ) ∧ (605525707/3906250000:ℝ) ≤ J 2 (21/20:ℝ) ∧ J 2 (21/20:ℝ) ≤ (77507339831/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_21_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (21/20:ℝ) (349937747517/1000000000000:ℝ) (341736103/976562500:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_43_40 : (341297753343/1000000000000:ℝ) ≤ Real.exp (-(43/40:ℝ)) ∧ Real.exp (-(43/40:ℝ)) ≤ (170648890069/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(43/80:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (9128233499/15625000000:ℝ) ≤ Real.exp (-(43/80:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(43/80:ℝ)) ≤ (146051741717/250000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(43/40:ℝ)) = Real.exp (-(43/80:ℝ)) * Real.exp (-(43/80:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(43/80:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_43_40 : (306373125517/500000000000:ℝ) ≤ J 0 (43/40:ℝ) ∧ J 0 (43/40:ℝ) ≤ (15318656899/25000000000:ℝ) ∧ (50502041097/200000000000:ℝ) ≤ J 1 (43/40:ℝ) ∧
    J 1 (43/40:ℝ) ≤ (126255126799/500000000000:ℝ) ∧ (19037515213/125000000000:ℝ) ≤ J 2 (43/40:ℝ) ∧ J 2 (43/40:ℝ) ≤ (152300236141/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_43_40
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (43/40:ℝ) (341297753343/1000000000000:ℝ) (170648890069/500000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_11_10 : (332871081303/1000000000000:ℝ) ≤ Real.exp (-(11/10:ℝ)) ∧ Real.exp (-(11/10:ℝ)) ≤ (41608889231/125000000000:ℝ) := by
  have h := Real.exp_bound (x := -(11/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (115389961661/200000000000:ℝ) ≤ Real.exp (-(11/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(11/20:ℝ)) ≤ (576949836509/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(11/10:ℝ)) = Real.exp (-(11/20:ℝ)) * Real.exp (-(11/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(11/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_11_10 : (75810100699/125000000000:ℝ) ≤ J 0 (11/10:ℝ) ∧ J 0 (11/10:ℝ) ≤ (30324041759/50000000000:ℝ) ∧ (62184020851/250000000000:ℝ) ≤ J 1 (11/10:ℝ) ∧
    J 1 (11/10:ℝ) ≤ (15546008743/62500000000:ℝ) ∧ (149637320873/1000000000000:ℝ) ≤ J 2 (11/10:ℝ) ∧ J 2 (11/10:ℝ) ≤ (149637453157/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_11_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (11/10:ℝ) (332871081303/1000000000000:ℝ) (41608889231/125000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_9_8 : (324652464443/1000000000000:ℝ) ≤ Real.exp (-(9/8:ℝ)) ∧ Real.exp (-(9/8:ℝ)) ≤ (324652503787/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(9/16:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (569782822173/1000000000000:ℝ) ≤ Real.exp (-(9/16:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(9/16:ℝ)) ≤ (284891428349/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(9/8:ℝ)) = Real.exp (-(9/16:ℝ)) * Real.exp (-(9/16:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(9/16:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_9_8 : (300154442761/500000000000:ℝ) ≤ J 0 (9/8:ℝ) ∧ J 0 (9/8:ℝ) ≤ (37519307531/62500000000:ℝ) ∧ (61256973719/250000000000:ℝ) ≤ J 1 (9/8:ℝ) ∧
    J 1 (9/8:ℝ) ≤ (30628495117/125000000000:ℝ) ∧ (3675628577/25000000000:ℝ) ≤ J 2 (9/8:ℝ) ∧ J 2 (9/8:ℝ) ≤ (36756323873/250000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_9_8
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (9/8:ℝ) (324652464443/1000000000000:ℝ) (324652503787/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_23_20 : (158318382923/500000000000:ℝ) ≤ Real.exp (-(23/20:ℝ)) ∧ Real.exp (-(23/20:ℝ)) ≤ (316636813201/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(23/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (140676216417/250000000000:ℝ) ≤ Real.exp (-(23/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(23/40:ℝ)) ≤ (112540981549/200000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(23/20:ℝ)) = Real.exp (-(23/40:ℝ)) * Real.exp (-(23/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(23/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_23_20 : (297114429043/500000000000:ℝ) ≤ J 0 (23/20:ℝ) ∧ J 0 (23/20:ℝ) ≤ (118845779853/200000000000:ℝ) ∧ (30173048357/125000000000:ℝ) ≤ J 1 (23/20:ℝ) ∧
    J 1 (23/20:ℝ) ≤ (241384463843/1000000000000:ℝ) ∧ (72231287179/500000000000:ℝ) ≤ J 2 (23/20:ℝ) ∧ J 2 (23/20:ℝ) ≤ (5778509977/40000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_23_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (23/20:ℝ) (158318382923/500000000000:ℝ) (316636813201/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_47_40 : (154409487713/500000000000:ℝ) ≤ Real.exp (-(47/40:ℝ)) ∧ Real.exp (-(47/40:ℝ)) ≤ (154409516089/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(47/80:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (555714832829/1000000000000:ℝ) ≤ Real.exp (-(47/80:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(47/80:ℝ)) ≤ (555714883891/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(47/40:ℝ)) = Real.exp (-(47/80:ℝ)) * Real.exp (-(47/80:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(47/80:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_47_40 : (11764782431/20000000000:ℝ) ≤ J 0 (47/40:ℝ) ∧ J 0 (47/40:ℝ) ≤ (588239169851/1000000000000:ℝ) ∧ (11890216569/50000000000:ℝ) ≤ J 1 (47/40:ℝ) ∧
    J 1 (47/40:ℝ) ≤ (237804420787/1000000000000:ℝ) ∧ (141948621773/1000000000000:ℝ) ≤ J 2 (47/40:ℝ) ∧ J 2 (47/40:ℝ) ≤ (141948822253/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_47_40
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (47/40:ℝ) (154409487713/500000000000:ℝ) (154409516089/500000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_6_5 : (30119420679/100000000000:ℝ) ≤ Real.exp (-(6/5:ℝ)) ∧ Real.exp (-(6/5:ℝ)) ≤ (301194274531/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(3/5:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (137202907857/250000000000:ℝ) ≤ Real.exp (-(3/5:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(3/5:ℝ)) ≤ (548811693143/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(6/5:ℝ)) = Real.exp (-(3/5:ℝ)) * Real.exp (-(3/5:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(3/5:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_6_5 : (582338104557/1000000000000:ℝ) ≤ J 0 (6/5:ℝ) ∧ J 0 (6/5:ℝ) ≤ (582338161009/1000000000000:ℝ) ∧ (117143262511/500000000000:ℝ) ≤ J 1 (6/5:ℝ) ∧
    J 1 (6/5:ℝ) ≤ (58571657129/250000000000:ℝ) ∧ (139482312927/1000000000000:ℝ) ≤ J 2 (6/5:ℝ) ∧ J 2 (6/5:ℝ) ≤ (34870635467/250000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_6_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (6/5:ℝ) (30119420679/100000000000:ℝ) (301194274531/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_5_4 : (286504789551/1000000000000:ℝ) ≤ Real.exp (-(5/4:ℝ)) ∧ Real.exp (-(5/4:ℝ)) ≤ (35813110619/125000000000:ℝ) := by
  have h := Real.exp_bound (x := -(5/8:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (133815355423/250000000000:ℝ) ≤ Real.exp (-(5/8:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(5/8:ℝ)) ≤ (535261510807/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(5/4:ℝ)) = Real.exp (-(5/8:ℝ)) * Real.exp (-(5/8:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(5/8:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_5_4 : (285398046019/500000000000:ℝ) ≤ J 0 (5/4:ℝ) ∧ J 0 (5/4:ℝ) ≤ (14269904209/25000000000:ℝ) ∧ (227432965669/1000000000000:ℝ) ≤ J 1 (5/4:ℝ) ∧
    J 1 (5/4:ℝ) ≤ (227433103047/1000000000000:ℝ) ∧ (33672209277/250000000000:ℝ) ≤ J 2 (5/4:ℝ) ∧ J 2 (5/4:ℝ) ≤ (67344566617/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_5_4
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (5/4:ℝ) (286504789551/1000000000000:ℝ) (35813110619/125000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_13_10 : (54506356551/200000000000:ℝ) ≤ Real.exp (-(13/10:ℝ)) ∧ Real.exp (-(13/10:ℝ)) ≤ (136265957593/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(13/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (522045766917/1000000000000:ℝ) ≤ Real.exp (-(13/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(13/20:ℝ)) ≤ (261022946877/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(13/10:ℝ)) = Real.exp (-(13/20:ℝ)) * Real.exp (-(13/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(13/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_13_10 : (69948854309/125000000000:ℝ) ≤ J 0 (13/10:ℝ) ∧ J 0 (13/10:ℝ) ≤ (559590936343/1000000000000:ℝ) ∧ (220814553297/1000000000000:ℝ) ≤ J 1 (13/10:ℝ) ∧
    J 1 (13/10:ℝ) ≤ (220814733529/1000000000000:ℝ) ∧ (130074762621/1000000000000:ℝ) ≤ J 2 (13/10:ℝ) ∧ J 2 (13/10:ℝ) ≤ (32518785443/250000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_13_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (13/10:ℝ) (54506356551/200000000000:ℝ) (136265957593/500000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_27_20 : (16202515399/62500000000:ℝ) ≤ Real.exp (-(27/20:ℝ)) ∧ Real.exp (-(27/20:ℝ)) ≤ (64810106947/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(27/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (509156406603/1000000000000:ℝ) ≤ Real.exp (-(27/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(27/40:ℝ)) ≤ (509156584743/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(27/20:ℝ)) = Real.exp (-(27/40:ℝ)) * Real.exp (-(27/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(27/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_27_20 : (548710794231/1000000000000:ℝ) ≤ J 0 (27/20:ℝ) ∧ J 0 (27/20:ℝ) ≤ (109742185721/200000000000:ℝ) ∧ (214422493661/1000000000000:ℝ) ≤ J 1 (27/20:ℝ) ∧
    J 1 (27/20:ℝ) ≤ (214422727571/1000000000000:ℝ) ∧ (125633007063/1000000000000:ℝ) ≤ J 2 (27/20:ℝ) ∧ J 2 (27/20:ℝ) ≤ (125633487969/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_27_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (27/20:ℝ) (16202515399/62500000000:ℝ) (64810106947/250000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_7_5 : (246596944403/1000000000000:ℝ) ≤ Real.exp (-(7/5:ℝ)) ∧ Real.exp (-(7/5:ℝ)) ≤ (61649297459/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(7/10:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (496585284119/1000000000000:ℝ) ≤ Real.exp (-(7/10:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(7/10:ℝ)) ≤ (496585531239/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(7/5:ℝ)) = Real.exp (-(7/10:ℝ)) * Real.exp (-(7/10:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(7/10:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_7_5 : (269072432201/500000000000:ℝ) ≤ J 0 (7/5:ℝ) ∧ J 0 (7/5:ℝ) ≤ (538145039713/1000000000000:ℝ) ∧ (6507760593/31250000000:ℝ) ≤ J 1 (7/5:ℝ) ∧
    J 1 (7/5:ℝ) ≤ (208248639507/1000000000000:ℝ) ∧ (60678388613/500000000000:ℝ) ≤ J 2 (7/5:ℝ) ∧ J 2 (7/5:ℝ) ≤ (24271476373/200000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_7_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (7/5:ℝ) (246596944403/1000000000000:ℝ) (61649297459/250000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_29_20 : (46914052327/200000000000:ℝ) ≤ Real.exp (-(29/20:ℝ)) ∧ Real.exp (-(29/20:ℝ)) ≤ (234570589909/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(29/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (484324541641/1000000000000:ℝ) ≤ Real.exp (-(29/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(29/40:ℝ)) ≤ (242162440269/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(29/20:ℝ)) = Real.exp (-(29/40:ℝ)) * Real.exp (-(29/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(29/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_29_20 : (263941175893/500000000000:ℝ) ≤ J 0 (29/20:ℝ) ∧ J 0 (29/20:ℝ) ≤ (527882578183/1000000000000:ℝ) ∧ (50570993427/250000000000:ℝ) ≤ J 1 (29/20:ℝ) ∧
    J 1 (29/20:ℝ) ≤ (2528554453/12500000000:ℝ) ∧ (58619778451/500000000000:ℝ) ≤ J 2 (29/20:ℝ) ∧ J 2 (29/20:ℝ) ≤ (7327519433/62500000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_29_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (29/20:ℝ) (46914052327/200000000000:ℝ) (234570589909/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_3_2 : (223130124707/1000000000000:ℝ) ≤ Real.exp (-(3/2:ℝ)) ∧ Real.exp (-(3/2:ℝ)) ≤ (1743207493/7812500000:ℝ) := by
  have h := Real.exp_bound (x := -(3/4:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (472366515227/1000000000000:ℝ) ≤ Real.exp (-(3/4:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(3/4:ℝ)) ≤ (94473395007/200000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(3/2:ℝ)) = Real.exp (-(3/4:ℝ)) * Real.exp (-(3/4:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(3/4:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_3_2 : (517912960597/1000000000000:ℝ) ≤ J 0 (3/2:ℝ) ∧ J 0 (3/2:ℝ) ≤ (129478312549/250000000000:ℝ) ∧ (39304320199/200000000000:ℝ) ≤ J 1 (3/2:ℝ) ∧
    J 1 (3/2:ℝ) ≤ (196522083659/1000000000000:ℝ) ∧ (56637547629/500000000000:ℝ) ≤ J 2 (3/2:ℝ) ∧ J 2 (3/2:ℝ) ≤ (14159503551/125000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_3_2
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (3/2:ℝ) (223130124707/1000000000000:ℝ) (1743207493/7812500000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_31_20 : (53061981709/250000000000:ℝ) ≤ Real.exp (-(31/20:ℝ)) ∧ Real.exp (-(31/20:ℝ)) ≤ (106124247971/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(31/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (460703730001/1000000000000:ℝ) ≤ Real.exp (-(31/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(31/40:ℝ)) ≤ (899813179/1953125000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(31/20:ℝ)) = Real.exp (-(31/40:ℝ)) * Real.exp (-(31/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(31/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_31_20 : (508226776811/1000000000000:ℝ) ≤ J 0 (31/20:ℝ) ∧ J 0 (31/20:ℝ) ≤ (508227143977/1000000000000:ℝ) ∧ (190953729593/1000000000000:ℝ) ≤ J 1 (31/20:ℝ) ∧
    J 1 (31/20:ℝ) ≤ (4773858341/25000000000:ℝ) ∧ (109457395641/1000000000000:ℝ) ≤ J 2 (31/20:ℝ) ∧ J 2 (31/20:ℝ) ≤ (109458542221/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_31_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (31/20:ℝ) (53061981709/250000000000:ℝ) (106124247971/500000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_8_5 : (50474114071/250000000000:ℝ) ≤ Real.exp (-(8/5:ℝ)) ∧ Real.exp (-(8/5:ℝ)) ≤ (201897194919/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(4/5:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (56166111931/125000000000:ℝ) ≤ Real.exp (-(4/5:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(4/5:ℝ)) ≤ (224664858689/500000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(8/5:ℝ)) = Real.exp (-(4/5:ℝ)) * Real.exp (-(4/5:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(4/5:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_8_5 : (19952570127/40000000000:ℝ) ≤ J 0 (8/5:ℝ) ∧ J 0 (8/5:ℝ) ≤ (498814714823/1000000000000:ℝ) ∧ (18557316141/100000000000:ℝ) ≤ J 1 (8/5:ℝ) ∧
    J 1 (8/5:ℝ) ≤ (185573911587/1000000000000:ℝ) ∧ (52890352469/500000000000:ℝ) ≤ J 2 (8/5:ℝ) ∧ J 2 (8/5:ℝ) ≤ (52891052153/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_8_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (8/5:ℝ) (50474114071/250000000000:ℝ) (201897194919/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_33_20 : (96024914151/500000000000:ℝ) ≤ Real.exp (-(33/20:ℝ)) ∧ Real.exp (-(33/20:ℝ)) ≤ (12003173661/62500000000:ℝ) := by
  have h := Real.exp_bound (x := -(33/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (438234900827/1000000000000:ℝ) ≤ Real.exp (-(33/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(33/40:ℝ)) ≤ (43823598503/100000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(33/20:ℝ)) = Real.exp (-(33/40:ℝ)) * Real.exp (-(33/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(33/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_33_20 : (244833097401/500000000000:ℝ) ≤ J 0 (33/20:ℝ) ∧ J 0 (33/20:ℝ) ≤ (489666770727/1000000000000:ℝ) ∧ (180372979531/1000000000000:ℝ) ≤ J 1 (33/20:ℝ) ∧
    J 1 (33/20:ℝ) ≤ (360747809/2000000000:ℝ) ∧ (4089580133/40000000000:ℝ) ≤ J 2 (33/20:ℝ) ∧ J 2 (33/20:ℝ) ≤ (102241200423/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_33_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (33/20:ℝ) (96024914151/500000000000:ℝ) (12003173661/62500000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_17_10 : (45670855099/250000000000:ℝ) ≤ Real.exp (-(17/10:ℝ)) ∧ Real.exp (-(17/10:ℝ)) ≤ (182684632879/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(17/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (427414810689/1000000000000:ℝ) ≤ Real.exp (-(17/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(17/20:ℝ)) ≤ (427416229077/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(17/10:ℝ)) = Real.exp (-(17/20:ℝ)) * Real.exp (-(17/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(17/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_17_10 : (96154749073/200000000000:ℝ) ≤ J 0 (17/10:ℝ) ∧ J 0 (17/10:ℝ) ≤ (480774458591/1000000000000:ℝ) ∧ (43836634189/250000000000:ℝ) ≤ J 1 (17/10:ℝ) ∧
    J 1 (17/10:ℝ) ≤ (175347669527/1000000000000:ℝ) ∧ (9882849449/100000000000:ℝ) ≤ J 2 (17/10:ℝ) ∧ J 2 (17/10:ℝ) ≤ (98830540387/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_17_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (17/10:ℝ) (45670855099/250000000000:ℝ) (182684632879/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_7_4 : (34754762147/200000000000:ℝ) ≤ Real.exp (-(7/4:ℝ)) ∧ Real.exp (-(7/4:ℝ)) ≤ (86887672889/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(7/8:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (83372372099/200000000000:ℝ) ≤ Real.exp (-(7/8:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(7/8:ℝ)) ≤ (416863701679/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(7/4:ℝ)) = Real.exp (-(7/8:ℝ)) * Real.exp (-(7/8:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(7/8:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_7_4 : (472128373841/1000000000000:ℝ) ≤ J 0 (7/4:ℝ) ∧ J 0 (7/4:ℝ) ≤ (472129251009/1000000000000:ℝ) ∧ (170487444607/1000000000000:ℝ) ≤ J 1 (7/4:ℝ) ∧
    J 1 (7/4:ℝ) ≤ (85244411507/500000000000:ℝ) ∧ (95542596249/1000000000000:ℝ) ≤ J 2 (7/4:ℝ) ∧ J 2 (7/4:ℝ) ≤ (95545048739/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_7_4
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (7/4:ℝ) (34754762147/200000000000:ℝ) (86887672889/500000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_9_5 : (6611948783/40000000000:ℝ) ≤ Real.exp (-(9/5:ℝ)) ∧ Real.exp (-(9/5:ℝ)) ≤ (165300648757/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(9/10:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (406569452339/1000000000000:ℝ) ≤ Real.exp (-(9/10:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(9/10:ℝ)) ≤ (101642956211/250000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(9/5:ℝ)) = Real.exp (-(9/10:ℝ)) * Real.exp (-(9/10:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(9/10:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_9_5 : (463721861801/1000000000000:ℝ) ≤ J 0 (9/5:ℝ) ∧ J 0 (9/5:ℝ) ≤ (46372293357/100000000000:ℝ) ∧ (82894781401/500000000000:ℝ) ≤ J 1 (9/5:ℝ) ∧
    J 1 (9/5:ℝ) ≤ (165791229997/1000000000000:ℝ) ∧ (46188465791/500000000000:ℝ) ≤ J 2 (9/5:ℝ) ∧ J 2 (9/5:ℝ) ≤ (92379855789/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_9_5
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (9/5:ℝ) (6611948783/40000000000:ℝ) (165300648757/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_37_20 : (78618476763/500000000000:ℝ) ≤ Real.exp (-(37/20:ℝ)) ∧ Real.exp (-(37/20:ℝ)) ≤ (9827460079/62500000000:ℝ) := by
  have h := Real.exp_bound (x := -(37/40:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (99132787691/250000000000:ℝ) ≤ Real.exp (-(37/40:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(37/40:ℝ)) ≤ (396534186753/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(37/20:ℝ)) = Real.exp (-(37/40:ℝ)) * Real.exp (-(37/40:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(37/40:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_37_20 : (56943286401/125000000000:ℝ) ≤ J 0 (37/20:ℝ) ∧ J 0 (37/20:ℝ) ≤ (455547592689/1000000000000:ℝ) ∧ (161246989159/1000000000000:ℝ) ≤ J 1 (37/20:ℝ) ∧
    J 1 (37/20:ℝ) ≤ (80624497071/500000000000:ℝ) ∧ (89326820029/1000000000000:ℝ) ≤ J 2 (37/20:ℝ) ∧ J 2 (37/20:ℝ) ≤ (89330289059/1000000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_37_20
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (37/20:ℝ) (78618476763/500000000000:ℝ) (9827460079/62500000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_19_10 : (29913670509/200000000000:ℝ) ≤ Real.exp (-(19/10:ℝ)) ∧ Real.exp (-(19/10:ℝ)) ≤ (149571337853/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(19/20:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (386740678679/1000000000000:ℝ) ≤ Real.exp (-(19/20:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(19/20:ℝ)) ≤ (48343067279/125000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(19/10:ℝ)) = Real.exp (-(19/20:ℝ)) * Real.exp (-(19/20:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(19/20:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_19_10 : (111898508177/250000000000:ℝ) ≤ J 0 (19/10:ℝ) ∧ J 0 (19/10:ℝ) ≤ (111898900981/250000000000:ℝ) ∧ (39213512481/250000000000:ℝ) ≤ J 1 (19/10:ℝ) ∧
    J 1 (19/10:ℝ) ≤ (31371289619/200000000000:ℝ) ∧ (86387769471/1000000000000:ℝ) ≤ J 2 (19/10:ℝ) ∧ J 2 (19/10:ℝ) ≤ (21597966269/250000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_19_10
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (19/10:ℝ) (29913670509/200000000000:ℝ) (149571337853/1000000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma E_2_1 : (33833718051/250000000000:ℝ) ≤ Real.exp (-(2:ℝ)) ∧ Real.exp (-(2:ℝ)) ≤ (16917422239/125000000000:ℝ) := by
  have h := Real.exp_bound (x := -(1:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (9196972063/25000000000:ℝ) ≤ Real.exp (-(1:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(1:ℝ)) ≤ (367885006369/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(2:ℝ)) = Real.exp (-(1:ℝ)) * Real.exp (-(1:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(1:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_2_1 : (108082577761/250000000000:ℝ) ≤ J 0 (2:ℝ) ∧ J 0 (2:ℝ) ≤ (216166281949/500000000000:ℝ) ∧ (74247733283/500000000000:ℝ) ≤ J 1 (2:ℝ) ∧
    J 1 (2:ℝ) ≤ (148498845847/1000000000000:ℝ) ∧ (8082577761/100000000000:ℝ) ≤ J 2 (2:ℝ) ∧ J 2 (2:ℝ) ≤ (16166281949/200000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_2_1
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (2:ℝ) (33833718051/250000000000:ℝ) (16917422239/125000000000:ℝ) (by norm_num) hl hu
  refine ⟨le_trans (by norm_num) a, le_trans b (by norm_num), le_trans (by norm_num) c,
    le_trans d (by norm_num), le_trans (by norm_num) e, le_trans f (by norm_num)⟩

lemma DRK_0 (K : ℝ) (h1 : (0:ℝ) ≤ K) (h2 : K ≤ (1/10:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_0_1
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_1_10
  exact D_box K K (95162581963/100000000000:ℝ) (46788401593/100000000000:ℝ) (30930613823/100000000000:ℝ) (1/2:ℝ) (1/3:ℝ) (0:ℝ) (1/10:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_1 (K : ℝ) (h1 : (1/10:ℝ) ≤ K) (h2 : K ≤ (1/5:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_1_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_1_5
  exact D_box K K (181269246921/200000000000:ℝ) (43807740763/100000000000:ℝ) (57424062181/200000000000:ℝ) (23394200813/50000000000:ℝ) (15465307243/50000000000:ℝ) (1/10:ℝ) (1/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_2 (K : ℝ) (h1 : (1/5:ℝ) ≤ K) (h2 : K ≤ (3/10:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_1_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_3_10
  exact D_box K K (431969632193/500000000000:ℝ) (12825108719/31250000000:ℝ) (53325824889/200000000000:ℝ) (10951935193/25000000000:ℝ) (14356015591/50000000000:ℝ) (1/5:ℝ) (3/10:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_3 (K : ℝ) (h1 : (3/10:ℝ) ≤ K) (h2 : K ≤ (2/5:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_3_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_2_5
  exact D_box K K (824199884897/1000000000000:ℝ) (384699597141/1000000000000:ℝ) (247697870603/1000000000000:ℝ) (410403479053/1000000000000:ℝ) (53325824949/200000000000:ℝ) (3/10:ℝ) (2/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_4 (K : ℝ) (h1 : (2/5:ℝ) ≤ K) (h2 : K ≤ (1/2:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_2_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_1_2
  exact D_box K K (98367335063/125000000000:ℝ) (45102005189/125000000000:ℝ) (28775355819/125000000000:ℝ) (384699597203/1000000000000:ℝ) (15481116933/62500000000:ℝ) (2/5:ℝ) (1/2:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_5 (K : ℝ) (h1 : (1/2:ℝ) ≤ K) (h2 : K ≤ (3/5:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_1_2
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_3_5
  exact D_box K K (75198060623/100000000000:ℝ) (169307474973/500000000000:ℝ) (42806087877/200000000000:ℝ) (45102005219/125000000000:ℝ) (28775355949/125000000000:ℝ) (1/2:ℝ) (3/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_6 (K : ℝ) (h1 : (3/5:ℝ) ≤ K) (h2 : K ≤ (7/10:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_3_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_7_10
  exact D_box K K (719163850817/1000000000000:ℝ) (19873084499/62500000000:ℝ) (99538142529/500000000000:ℝ) (338614950747/1000000000000:ℝ) (214030442353/1000000000000:ℝ) (3/5:ℝ) (7/10:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_7 (K : ℝ) (h1 : (7/10:ℝ) ≤ K) (h2 : K ≤ (3/4:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_7_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_3_4
  exact D_box K K (703511261473/1000000000000:ℝ) (308192943437/1000000000000:ℝ) (192025777307/1000000000000:ℝ) (317969354351/1000000000000:ℝ) (99538146397/500000000000:ℝ) (7/10:ℝ) (3/4:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_8 (K : ℝ) (h1 : (3/4:ℝ) ≤ K) (h2 : K ≤ (4/5:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_3_4
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_4_5
  exact D_box K K (688338792343/1000000000000:ℝ) (298762282773/1000000000000:ℝ) (185244499277/1000000000000:ℝ) (308192947287/1000000000000:ℝ) (9601289461/50000000000:ℝ) (3/4:ℝ) (4/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_9 (K : ℝ) (h1 : (4/5:ℝ) ≤ K) (h2 : K ≤ (17/20:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_4_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_17_20
  exact D_box K K (336814743927/500000000000:ℝ) (289664179447/1000000000000:ℝ) (44680418697/250000000000:ℝ) (4668160763/15625000000:ℝ) (46311129279/250000000000:ℝ) (4/5:ℝ) (17/20:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_10 (K : ℝ) (h1 : (17/20:ℝ) ≤ K) (h2 : K ≤ (9/10:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_17_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_9_10
  exact D_box K K (329683519311/500000000000:ℝ) (35110746303/125000000000:ℝ) (172446972899/1000000000000:ℝ) (289664188727/1000000000000:ℝ) (178721700887/1000000000000:ℝ) (17/20:ℝ) (9/10:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_11 (K : ℝ) (h1 : (9/10:ℝ) ≤ K) (h2 : K ≤ (37/40:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_9_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_37_40
  exact D_box K K (326199229177/500000000000:ℝ) (276613007927/1000000000000:ℝ) (6775982263/40000000000:ℝ) (280885984293/1000000000000:ℝ) (86223505143/500000000000:ℝ) (9/10:ℝ) (37/40:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_12 (K : ℝ) (h1 : (37/40:ℝ) ≤ K) (h2 : K ≤ (19/20:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_37_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_19_20
  exact D_box K K (64553575561/100000000000:ℝ) (136207749179/500000000000:ℝ) (41602622249/250000000000:ℝ) (8644157023/31250000000:ℝ) (33879920199/200000000000:ℝ) (37/40:ℝ) (19/20:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_13 (K : ℝ) (h1 : (19/20:ℝ) ≤ K) (h2 : K ≤ (39/40:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_19_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_39_40
  exact D_box K K (638777062121/1000000000000:ℝ) (268291997629/1000000000000:ℝ) (4086964893/25000000000:ℝ) (136207759311/500000000000:ℝ) (166410541527/1000000000000:ℝ) (19/20:ℝ) (39/40:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_14 (K : ℝ) (h1 : (39/40:ℝ) ≤ K) (h2 : K ≤ (79/80:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_39_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_79_80
  exact D_box K K (317718072403/500000000000:ℝ) (266257557267/1000000000000:ℝ) (81016864573/500000000000:ℝ) (13414601097/50000000000:ℝ) (40869664397/250000000000:ℝ) (39/40:ℝ) (79/80:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_15 (K : ℝ) (h1 : (79/80:ℝ) ≤ K) (h2 : K ≤ (1:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_79_80
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_1_1
  exact D_box K K (632120545357/1000000000000:ℝ) (264241090713/1000000000000:ℝ) (32120545357/200000000000:ℝ) (66564395961/250000000000:ℝ) (81016898087/500000000000:ℝ) (79/80:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK (K : ℝ) (h0 : (0:ℝ) ≤ K) (h1 : K ≤ (1:ℝ)) : 0 ≤ Dfun K K := by
  rcases le_total K (1/10:ℝ) with c0 | c0
  · exact DRK_0 K h0 c0
  rcases le_total K (1/5:ℝ) with c1 | c1
  · exact DRK_1 K c0 c1
  rcases le_total K (3/10:ℝ) with c2 | c2
  · exact DRK_2 K c1 c2
  rcases le_total K (2/5:ℝ) with c3 | c3
  · exact DRK_3 K c2 c3
  rcases le_total K (1/2:ℝ) with c4 | c4
  · exact DRK_4 K c3 c4
  rcases le_total K (3/5:ℝ) with c5 | c5
  · exact DRK_5 K c4 c5
  rcases le_total K (7/10:ℝ) with c6 | c6
  · exact DRK_6 K c5 c6
  rcases le_total K (3/4:ℝ) with c7 | c7
  · exact DRK_7 K c6 c7
  rcases le_total K (4/5:ℝ) with c8 | c8
  · exact DRK_8 K c7 c8
  rcases le_total K (17/20:ℝ) with c9 | c9
  · exact DRK_9 K c8 c9
  rcases le_total K (9/10:ℝ) with c10 | c10
  · exact DRK_10 K c9 c10
  rcases le_total K (37/40:ℝ) with c11 | c11
  · exact DRK_11 K c10 c11
  rcases le_total K (19/20:ℝ) with c12 | c12
  · exact DRK_12 K c11 c12
  rcases le_total K (39/40:ℝ) with c13 | c13
  · exact DRK_13 K c12 c13
  rcases le_total K (79/80:ℝ) with c14 | c14
  · exact DRK_14 K c13 c14
  exact DRK_15 K c14 h1

lemma DR1_0 (K : ℝ) (h1 : (1:ℝ) ≤ K) (h2 : K ≤ (81/80:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_1_1
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_81_80
  exact D_box 1 K (62883004017/100000000000:ℝ) (65560606381/250000000000:ℝ) (79592724307/500000000000:ℝ) (132120559867/500000000000:ℝ) (32120559867/200000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_1 (K : ℝ) (h1 : (81/80:ℝ) ≤ K) (h2 : K ≤ (41/40:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_81_80
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_41_40
  exact D_box 1 K (39097775487/62500000000:ℝ) (65065347751/250000000000:ℝ) (39445439023/250000000000:ℝ) (262242457183/1000000000000:ℝ) (6367421083/40000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_2 (K : ℝ) (h1 : (41/40:ℝ) ≤ K) (h2 : K ≤ (21/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_41_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_21_20
  exact D_box 1 K (619106886217/1000000000000:ℝ) (256351539757/1000000000000:ℝ) (605525707/3906250000:ℝ) (520522851/2000000000:ℝ) (157781840861/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_3 (K : ℝ) (h1 : (21/20:ℝ) ≤ K) (h2 : K ≤ (43/40:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_21_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_43_40
  exact D_box 1 K (306373125517/500000000000:ℝ) (50502041097/200000000000:ℝ) (19037515213/125000000000:ℝ) (256351580581/1000000000000:ℝ) (77507339831/500000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_4 (K : ℝ) (h1 : (43/40:ℝ) ≤ K) (h2 : K ≤ (11/10:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_43_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_11_10
  exact D_box 1 K (75810100699/125000000000:ℝ) (62184020851/250000000000:ℝ) (149637320873/1000000000000:ℝ) (126255126799/500000000000:ℝ) (152300236141/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_5 (K : ℝ) (h1 : (11/10:ℝ) ≤ K) (h2 : K ≤ (9/8:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_11_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_9_8
  exact D_box 1 K (300154442761/500000000000:ℝ) (61256973719/250000000000:ℝ) (3675628577/25000000000:ℝ) (15546008743/62500000000:ℝ) (149637453157/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_6 (K : ℝ) (h1 : (9/8:ℝ) ≤ K) (h2 : K ≤ (23/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_9_8
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_23_20
  exact D_box 1 K (297114429043/500000000000:ℝ) (30173048357/125000000000:ℝ) (72231287179/500000000000:ℝ) (30628495117/125000000000:ℝ) (36756323873/250000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_7 (K : ℝ) (h1 : (23/20:ℝ) ≤ K) (h2 : K ≤ (47/40:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_23_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_47_40
  exact D_box 1 K (11764782431/20000000000:ℝ) (11890216569/50000000000:ℝ) (141948621773/1000000000000:ℝ) (241384463843/1000000000000:ℝ) (5778509977/40000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_8 (K : ℝ) (h1 : (47/40:ℝ) ≤ K) (h2 : K ≤ (6/5:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_47_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_6_5
  exact D_box 1 K (582338104557/1000000000000:ℝ) (117143262511/500000000000:ℝ) (139482312927/1000000000000:ℝ) (237804420787/1000000000000:ℝ) (141948822253/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_9 (K : ℝ) (h1 : (6/5:ℝ) ≤ K) (h2 : K ≤ (5/4:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_6_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_5_4
  exact D_box 1 K (285398046019/500000000000:ℝ) (227432965669/1000000000000:ℝ) (33672209277/250000000000:ℝ) (58571657129/250000000000:ℝ) (34870635467/250000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_10 (K : ℝ) (h1 : (5/4:ℝ) ≤ K) (h2 : K ≤ (13/10:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_5_4
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_13_10
  exact D_box 1 K (69948854309/125000000000:ℝ) (220814553297/1000000000000:ℝ) (130074762621/1000000000000:ℝ) (227433103047/1000000000000:ℝ) (67344566617/500000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_11 (K : ℝ) (h1 : (13/10:ℝ) ≤ K) (h2 : K ≤ (27/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_13_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_27_20
  exact D_box 1 K (548710794231/1000000000000:ℝ) (214422493661/1000000000000:ℝ) (125633007063/1000000000000:ℝ) (220814733529/1000000000000:ℝ) (32518785443/250000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_12 (K : ℝ) (h1 : (27/20:ℝ) ≤ K) (h2 : K ≤ (7/5:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_27_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_7_5
  exact D_box 1 K (269072432201/500000000000:ℝ) (6507760593/31250000000:ℝ) (60678388613/500000000000:ℝ) (214422727571/1000000000000:ℝ) (125633487969/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_13 (K : ℝ) (h1 : (7/5:ℝ) ≤ K) (h2 : K ≤ (29/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_7_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_29_20
  exact D_box 1 K (263941175893/500000000000:ℝ) (50570993427/250000000000:ℝ) (58619778451/500000000000:ℝ) (208248639507/1000000000000:ℝ) (24271476373/200000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_14 (K : ℝ) (h1 : (29/20:ℝ) ≤ K) (h2 : K ≤ (3/2:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_29_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_3_2
  exact D_box 1 K (517912960597/1000000000000:ℝ) (39304320199/200000000000:ℝ) (56637547629/500000000000:ℝ) (2528554453/12500000000:ℝ) (7327519433/62500000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_15 (K : ℝ) (h1 : (3/2:ℝ) ≤ K) (h2 : K ≤ (31/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_3_2
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_31_20
  exact D_box 1 K (508226776811/1000000000000:ℝ) (190953729593/1000000000000:ℝ) (109457395641/1000000000000:ℝ) (196522083659/1000000000000:ℝ) (14159503551/125000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_16 (K : ℝ) (h1 : (31/20:ℝ) ≤ K) (h2 : K ≤ (33/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_31_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_33_20
  exact D_box 1 K (244833097401/500000000000:ℝ) (180372979531/1000000000000:ℝ) (4089580133/40000000000:ℝ) (4773858341/25000000000:ℝ) (109458542221/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_17 (K : ℝ) (h1 : (33/20:ℝ) ≤ K) (h2 : K ≤ (7/4:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_33_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_7_4
  exact D_box 1 K (472128373841/1000000000000:ℝ) (170487444607/1000000000000:ℝ) (95542596249/1000000000000:ℝ) (360747809/2000000000:ℝ) (102241200423/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_18 (K : ℝ) (h1 : (7/4:ℝ) ≤ K) (h2 : K ≤ (37/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_7_4
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_37_20
  exact D_box 1 K (56943286401/125000000000:ℝ) (161246989159/1000000000000:ℝ) (89326820029/1000000000000:ℝ) (85244411507/500000000000:ℝ) (95545048739/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_19 (K : ℝ) (h1 : (37/20:ℝ) ≤ K) (h2 : K ≤ (2:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_37_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_2_1
  exact D_box 1 K (108082577761/250000000000:ℝ) (74247733283/500000000000:ℝ) (8082577761/100000000000:ℝ) (80624497071/500000000000:ℝ) (89330289059/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1 (K : ℝ) (h0 : (1:ℝ) ≤ K) (h1 : K ≤ (2:ℝ)) : 0 ≤ Dfun 1 K := by
  rcases le_total K (81/80:ℝ) with c0 | c0
  · exact DR1_0 K h0 c0
  rcases le_total K (41/40:ℝ) with c1 | c1
  · exact DR1_1 K c0 c1
  rcases le_total K (21/20:ℝ) with c2 | c2
  · exact DR1_2 K c1 c2
  rcases le_total K (43/40:ℝ) with c3 | c3
  · exact DR1_3 K c2 c3
  rcases le_total K (11/10:ℝ) with c4 | c4
  · exact DR1_4 K c3 c4
  rcases le_total K (9/8:ℝ) with c5 | c5
  · exact DR1_5 K c4 c5
  rcases le_total K (23/20:ℝ) with c6 | c6
  · exact DR1_6 K c5 c6
  rcases le_total K (47/40:ℝ) with c7 | c7
  · exact DR1_7 K c6 c7
  rcases le_total K (6/5:ℝ) with c8 | c8
  · exact DR1_8 K c7 c8
  rcases le_total K (5/4:ℝ) with c9 | c9
  · exact DR1_9 K c8 c9
  rcases le_total K (13/10:ℝ) with c10 | c10
  · exact DR1_10 K c9 c10
  rcases le_total K (27/20:ℝ) with c11 | c11
  · exact DR1_11 K c10 c11
  rcases le_total K (7/5:ℝ) with c12 | c12
  · exact DR1_12 K c11 c12
  rcases le_total K (29/20:ℝ) with c13 | c13
  · exact DR1_13 K c12 c13
  rcases le_total K (3/2:ℝ) with c14 | c14
  · exact DR1_14 K c13 c14
  rcases le_total K (31/20:ℝ) with c15 | c15
  · exact DR1_15 K c14 c15
  rcases le_total K (33/20:ℝ) with c16 | c16
  · exact DR1_16 K c15 c16
  rcases le_total K (7/4:ℝ) with c17 | c17
  · exact DR1_17 K c16 c17
  rcases le_total K (37/20:ℝ) with c18 | c18
  · exact DR1_18 K c17 c18
  exact DR1_19 K c18 h1

lemma DRKm1_0 (K : ℝ) (h1 : (1:ℝ) ≤ K) (h2 : K ≤ (6/5:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_1_1
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_6_5
  exact D_box (K - 1) K (582338104557/1000000000000:ℝ) (117143262511/500000000000:ℝ) (139482312927/1000000000000:ℝ) (132120559867/500000000000:ℝ) (32120559867/200000000000:ℝ) (0:ℝ) (1/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRKm1_1 (K : ℝ) (h1 : (6/5:ℝ) ≤ K) (h2 : K ≤ (7/5:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_6_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_7_5
  exact D_box (K - 1) K (269072432201/500000000000:ℝ) (6507760593/31250000000:ℝ) (60678388613/500000000000:ℝ) (58571657129/250000000000:ℝ) (34870635467/250000000000:ℝ) (1/5:ℝ) (2/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRKm1_2 (K : ℝ) (h1 : (7/5:ℝ) ≤ K) (h2 : K ≤ (8/5:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_7_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_8_5
  exact D_box (K - 1) K (19952570127/40000000000:ℝ) (18557316141/100000000000:ℝ) (52890352469/500000000000:ℝ) (208248639507/1000000000000:ℝ) (24271476373/200000000000:ℝ) (2/5:ℝ) (3/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRKm1_3 (K : ℝ) (h1 : (8/5:ℝ) ≤ K) (h2 : K ≤ (17/10:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_8_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_17_10
  exact D_box (K - 1) K (96154749073/200000000000:ℝ) (43836634189/250000000000:ℝ) (9882849449/100000000000:ℝ) (185573911587/1000000000000:ℝ) (52891052153/500000000000:ℝ) (3/5:ℝ) (7/10:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRKm1_4 (K : ℝ) (h1 : (17/10:ℝ) ≤ K) (h2 : K ≤ (9/5:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_17_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_9_5
  exact D_box (K - 1) K (463721861801/1000000000000:ℝ) (82894781401/500000000000:ℝ) (46188465791/500000000000:ℝ) (175347669527/1000000000000:ℝ) (98830540387/1000000000000:ℝ) (7/10:ℝ) (4/5:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRKm1_5 (K : ℝ) (h1 : (9/5:ℝ) ≤ K) (h2 : K ≤ (19/10:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_9_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_19_10
  exact D_box (K - 1) K (111898508177/250000000000:ℝ) (39213512481/250000000000:ℝ) (86387769471/1000000000000:ℝ) (165791229997/1000000000000:ℝ) (92379855789/1000000000000:ℝ) (4/5:ℝ) (9/10:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRKm1_6 (K : ℝ) (h1 : (19/10:ℝ) ≤ K) (h2 : K ≤ (2:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_19_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_2_1
  exact D_box (K - 1) K (108082577761/250000000000:ℝ) (74247733283/500000000000:ℝ) (8082577761/100000000000:ℝ) (31371289619/200000000000:ℝ) (21597966269/250000000000:ℝ) (9/10:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRKm1 (K : ℝ) (h0 : (1:ℝ) ≤ K) (h1 : K ≤ (2:ℝ)) : 0 ≤ Dfun (K - 1) K := by
  rcases le_total K (6/5:ℝ) with c0 | c0
  · exact DRKm1_0 K h0 c0
  rcases le_total K (7/5:ℝ) with c1 | c1
  · exact DRKm1_1 K c0 c1
  rcases le_total K (8/5:ℝ) with c2 | c2
  · exact DRKm1_2 K c1 c2
  rcases le_total K (17/10:ℝ) with c3 | c3
  · exact DRKm1_3 K c2 c3
  rcases le_total K (9/5:ℝ) with c4 | c4
  · exact DRKm1_4 K c3 c4
  rcases le_total K (19/10:ℝ) with c5 | c5
  · exact DRKm1_5 K c4 c5
  exact DRKm1_6 K c5 h1

end OfflineStochMatch.Attenuation.PhiProof

open OfflineStochMatch.Attenuation.PhiProof in
theorem solution (p K R : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hRK : R ≤ K) (hK : K ≤ R + 1) :
    0 ≤ p ^ 2 / 2 * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + (1 - 2 * p + R * p + p ^ 2 / 2) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))
      + R * (p / 2 - 3 / 2) * (∫ v in (0 : ℝ)..1, v ^ 2 * Real.exp (-(v * K))) := by
  have e0 : (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) = J 0 K := by
    unfold J; simp only [pow_zero, one_mul]
  have e1 : (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))) = J 1 K := by
    unfold J; simp only [pow_one]
  have e2 : (∫ v in (0 : ℝ)..1, v ^ 2 * Real.exp (-(v * K))) = J 2 K := rfl
  rw [e0, e1, e2]
  have hD : 0 ≤ Dfun R K := by
    rcases le_total K 1 with hK1 | hK1
    · exact D_chord K R 0 K hR0 hRK (D_zero K) (DRK K (by linarith) hK1)
    · exact D_chord K R (K - 1) 1 (by linarith) hR1 (DRKm1 K hK1 (by linarith))
        (DR1 K hK1 (by linarith))
  have hα := J0_pos K
  have h1 := J_nonneg 1 K
  unfold Dfun at hD
  have hαp : 0 < (J 0 K + J 1 K) / 2 := by linarith
  have key : 4 * ((J 0 K + J 1 K) / 2) * (p ^ 2 / 2 * J 0 K + (1 - 2 * p + R * p + p ^ 2 / 2) * J 1 K
      + R * (p / 2 - 3 / 2) * J 2 K)
      = (2 * ((J 0 K + J 1 K) / 2) * p + ((R - 2) * J 1 K + R * J 2 K / 2)) ^ 2
        + (4 * ((J 0 K + J 1 K) / 2) * (J 1 K - 3 / 2 * R * J 2 K)
          - ((R - 2) * J 1 K + R * J 2 K / 2) ^ 2) := by ring
  have : 0 ≤ 4 * ((J 0 K + J 1 K) / 2) * (p ^ 2 / 2 * J 0 K + (1 - 2 * p + R * p + p ^ 2 / 2) * J 1 K
      + R * (p / 2 - 3 / 2) * J 2 K) := by
    rw [key]; exact add_nonneg (sq_nonneg _) hD
  exact (mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < 4 * ((J 0 K + J 1 K) / 2))).1 this
