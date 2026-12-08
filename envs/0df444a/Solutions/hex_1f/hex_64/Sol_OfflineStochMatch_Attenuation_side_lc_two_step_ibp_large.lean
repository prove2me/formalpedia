-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_step_ibp_large
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:20:40.321671+00:00
-- url     : https://prove2.me/submissions/7d40e691-9aa4-4243-9f46-536479989d20
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_11.hex_47.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_ibp_big


namespace OfflineStochMatch.Attenuation.PhiEps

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
  4 * ((J 0 K + J 1 K) / 2) * (J 1 K - 3 / 2 * R * J 2 K - 1 / 1000) - ((R - 2) * J 1 K + R * J 2 K / 2) ^ 2

lemma D_box (R K j0l j1l j2l j1u j2u Rlo Rhi : ℝ)
    (h0 : j0l ≤ J 0 K) (h1 : j1l ≤ J 1 K) (h1u : J 1 K ≤ j1u) (h2 : j2l ≤ J 2 K) (h2u : J 2 K ≤ j2u)
    (hRlo : Rlo ≤ R) (hRhi : R ≤ Rhi) (hRlo0 : 0 ≤ Rlo) (hRhi1 : Rhi ≤ 1) (hj2l : 0 ≤ j2l)
    (hal : 0 ≤ j0l + j1l) (hga : 0 ≤ j1l - 3 / 2 * Rhi * j2u - 1 / 1000) (hbm : 0 ≤ (2 - Rlo) * j1u - Rlo * j2l / 2)
    (hnum : ((2 - Rlo) * j1u - Rlo * j2l / 2) ^ 2 ≤ 4 * ((j0l + j1l) / 2) * (j1l - 3 / 2 * Rhi * j2u - 1 / 1000)) :
    0 ≤ Dfun R K := by
  unfold Dfun
  have hJ2 := J_nonneg 2 K
  have hJ1 := J_nonneg 1 K
  have h21 := J_le_succ 1 K
  have hR0 : 0 ≤ R := le_trans hRlo0 hRlo
  have hα : (j0l + j1l) / 2 ≤ (J 0 K + J 1 K) / 2 := by linarith
  have hγ : j1l - 3 / 2 * Rhi * j2u - 1 / 1000 ≤ J 1 K - 3 / 2 * R * J 2 K - 1 / 1000 := by
    have : R * J 2 K ≤ Rhi * j2u := mul_le_mul hRhi h2u hJ2 (by linarith)
    linarith
  have hprod : 4 * ((j0l + j1l) / 2) * (j1l - 3 / 2 * Rhi * j2u - 1 / 1000)
      ≤ 4 * ((J 0 K + J 1 K) / 2) * (J 1 K - 3 / 2 * R * J 2 K - 1 / 1000) := by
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

lemma E_77_80 : (381936848561/1000000000000:ℝ) ≤ Real.exp (-(77/80:ℝ)) ∧ Real.exp (-(77/80:ℝ)) ≤ (95484214761/250000000000:ℝ) := by
  have h := Real.exp_bound (x := -(77/160:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (618010395189/1000000000000:ℝ) ≤ Real.exp (-(77/160:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(77/160:ℝ)) ≤ (618010403669/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(77/80:ℝ)) = Real.exp (-(77/160:ℝ)) * Real.exp (-(77/160:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(77/160:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_77_80 : (642143523071/1000000000000:ℝ) ≤ J 0 (77/80:ℝ) ∧ J 0 (77/80:ℝ) ≤ (642143533963/1000000000000:ℝ) ∧ (135172293001/500000000000:ℝ) ≤ J 1 (77/80:ℝ) ∧
    J 1 (77/80:ℝ) ≤ (27034460821/100000000000:ℝ) ∧ (16493746801/100000000000:ℝ) ≤ J 2 (77/80:ℝ) ∧ J 2 (77/80:ℝ) ≤ (20617190631/125000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_77_80
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (77/80:ℝ) (381936848561/1000000000000:ℝ) (95484214761/250000000000:ℝ) (by norm_num) hl hu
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

lemma E_159_160 : (185092943417/500000000000:ℝ) ≤ Real.exp (-(159/160:ℝ)) ∧ Real.exp (-(159/160:ℝ)) ≤ (23136618787/62500000000:ℝ) := by
  have h := Real.exp_bound (x := -(159/320:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (15210725797/25000000000:ℝ) ≤ Real.exp (-(159/320:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(159/320:ℝ)) ≤ (121685808637/200000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(159/160:ℝ)) = Real.exp (-(159/320:ℝ)) * Real.exp (-(159/320:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(159/320:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_159_160 : (158443798593/250000000000:ℝ) ≤ J 0 (159/160:ℝ) ∧ J 0 (159/160:ℝ) ≤ (316887604109/500000000000:ℝ) ∧ (265247088081/1000000000000:ℝ) ≤ J 1 (159/160:ℝ) ∧
    J 1 (159/160:ℝ) ≤ (132623557929/500000000000:ℝ) ∧ (80658251859/500000000000:ℝ) ≤ J 2 (159/160:ℝ) ∧ J 2 (159/160:ℝ) ≤ (80658286733/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_159_160
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (159/160:ℝ) (185092943417/500000000000:ℝ) (23136618787/62500000000:ℝ) (by norm_num) hl hu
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

lemma E_83_80 : (44292427837/125000000000:ℝ) ≤ Real.exp (-(83/80:ℝ)) ∧ Real.exp (-(83/80:ℝ)) ≤ (354339442531/1000000000000:ℝ) := by
  have h := Real.exp_bound (x := -(83/160:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (595264162113/1000000000000:ℝ) ≤ Real.exp (-(83/160:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(83/160:ℝ)) ≤ (595264178773/1000000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(83/80:ℝ)) = Real.exp (-(83/160:ℝ)) * Real.exp (-(83/160:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(83/160:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_83_80 : (124464685777/200000000000:ℝ) ≤ J 0 (83/80:ℝ) ∧ J 0 (83/80:ℝ) ≤ (155580862001/250000000000:ℝ) ∧ (258297818173/1000000000000:ℝ) ≤ J 1 (83/80:ℝ) ∧
    J 1 (83/80:ℝ) ≤ (258297855719/1000000000000:ℝ) ∧ (156391512111/1000000000000:ℝ) ≤ J 2 (83/80:ℝ) ∧ J 2 (83/80:ℝ) ≤ (78195801803/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_83_80
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (83/80:ℝ) (44292427837/125000000000:ℝ) (354339442531/1000000000000:ℝ) (by norm_num) hl hu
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

lemma E_17_16 : (345590750809/1000000000000:ℝ) ≤ Real.exp (-(17/16:ℝ)) ∧ Real.exp (-(17/16:ℝ)) ≤ (172795387539/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(17/32:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (587869671619/1000000000000:ℝ) ≤ Real.exp (-(17/32:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(17/32:ℝ)) ≤ (29393484613/50000000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(17/16:ℝ)) = Real.exp (-(17/32:ℝ)) * Real.exp (-(17/32:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(17/32:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_17_16 : (76989320579/125000000000:ℝ) ≤ J 0 (17/16:ℝ) ∧ J 0 (17/16:ℝ) ≤ (307957293737/500000000000:ℝ) ∧ (31802798771/125000000000:ℝ) ≤ J 1 (17/16:ℝ) ∧
    J 1 (17/16:ℝ) ≤ (254422434509/1000000000000:ℝ) ∧ (153650828479/1000000000000:ℝ) ≤ J 2 (17/16:ℝ) ∧ J 2 (17/16:ℝ) ≤ (150049741/976562500:ℝ) := by
  obtain ⟨hl, hu⟩ := E_17_16
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (17/16:ℝ) (345590750809/1000000000000:ℝ) (172795387539/500000000000:ℝ) (by norm_num) hl hu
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

lemma E_49_40 : (293757694193/1000000000000:ℝ) ≤ Real.exp (-(49/40:ℝ)) ∧ Real.exp (-(49/40:ℝ)) ≤ (146878887367/500000000000:ℝ) := by
  have h := Real.exp_bound (x := -(49/80:ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  have hl : (135498545701/250000000000:ℝ) ≤ Real.exp (-(49/80:ℝ)) := by linarith [h.1, h.2]
  have hu : Real.exp (-(49/80:ℝ)) ≤ (33874641069/62500000000:ℝ) := by linarith [h.1, h.2]
  have hs : Real.exp (-(49/40:ℝ)) = Real.exp (-(49/80:ℝ)) * Real.exp (-(49/80:ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (-(49/80:ℝ))
  rw [hs]
  constructor
  · nlinarith [mul_le_mul hl hl (by norm_num) hp.le]
  · nlinarith [mul_le_mul hu hu hp.le (by norm_num)]

lemma P_49_40 : (576524265523/1000000000000:ℝ) ≤ J 0 (49/40:ℝ) ∧ J 0 (49/40:ℝ) ≤ (72065541409/125000000000:ℝ) ∧ (230829788399/1000000000000:ℝ) ≤ J 1 (49/40:ℝ) ∧
    J 1 (49/40:ℝ) ≤ (230829907819/1000000000000:ℝ) ∧ (137062695563/1000000000000:ℝ) ≤ J 2 (49/40:ℝ) ∧ J 2 (49/40:ℝ) ≤ (68531478141/500000000000:ℝ) := by
  obtain ⟨hl, hu⟩ := E_49_40
  obtain ⟨a, b, c, d, e, f⟩ := J_pt (49/40:ℝ) (293757694193/1000000000000:ℝ) (146878887367/500000000000:ℝ) (by norm_num) hl hu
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

lemma DRK_13 (K : ℝ) (h1 : (19/20:ℝ) ≤ K) (h2 : K ≤ (77/80:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_19_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_77_80
  exact D_box K K (642143523071/1000000000000:ℝ) (135172293001/500000000000:ℝ) (16493746801/100000000000:ℝ) (136207759311/500000000000:ℝ) (166410541527/1000000000000:ℝ) (19/20:ℝ) (77/80:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_14 (K : ℝ) (h1 : (77/80:ℝ) ≤ K) (h2 : K ≤ (39/40:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_77_80
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_39_40
  exact D_box K K (638777062121/1000000000000:ℝ) (268291997629/1000000000000:ℝ) (4086964893/25000000000:ℝ) (27034460821/100000000000:ℝ) (20617190631/125000000000:ℝ) (77/80:ℝ) (39/40:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_15 (K : ℝ) (h1 : (39/40:ℝ) ≤ K) (h2 : K ≤ (79/80:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_39_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_79_80
  exact D_box K K (317718072403/500000000000:ℝ) (266257557267/1000000000000:ℝ) (81016864573/500000000000:ℝ) (13414601097/50000000000:ℝ) (40869664397/250000000000:ℝ) (39/40:ℝ) (79/80:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_16 (K : ℝ) (h1 : (79/80:ℝ) ≤ K) (h2 : K ≤ (159/160:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_79_80
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_159_160
  exact D_box K K (158443798593/250000000000:ℝ) (265247088081/1000000000000:ℝ) (80658251859/500000000000:ℝ) (66564395961/250000000000:ℝ) (81016898087/500000000000:ℝ) (79/80:ℝ) (159/160:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DRK_17 (K : ℝ) (h1 : (159/160:ℝ) ≤ K) (h2 : K ≤ (1:ℝ)) : 0 ≤ Dfun K K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_159_160
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_1_1
  exact D_box K K (632120545357/1000000000000:ℝ) (264241090713/1000000000000:ℝ) (32120545357/200000000000:ℝ) (132623557929/500000000000:ℝ) (80658286733/500000000000:ℝ) (159/160:ℝ) (1:ℝ)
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
  rcases le_total K (77/80:ℝ) with c13 | c13
  · exact DRK_13 K c12 c13
  rcases le_total K (39/40:ℝ) with c14 | c14
  · exact DRK_14 K c13 c14
  rcases le_total K (79/80:ℝ) with c15 | c15
  · exact DRK_15 K c14 c15
  rcases le_total K (159/160:ℝ) with c16 | c16
  · exact DRK_16 K c15 c16
  exact DRK_17 K c16 h1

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

lemma DR1_2 (K : ℝ) (h1 : (41/40:ℝ) ≤ K) (h2 : K ≤ (83/80:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_41_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_83_80
  exact D_box 1 K (124464685777/200000000000:ℝ) (258297818173/1000000000000:ℝ) (156391512111/1000000000000:ℝ) (520522851/2000000000:ℝ) (157781840861/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_3 (K : ℝ) (h1 : (83/80:ℝ) ≤ K) (h2 : K ≤ (21/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_83_80
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_21_20
  exact D_box 1 K (619106886217/1000000000000:ℝ) (256351539757/1000000000000:ℝ) (605525707/3906250000:ℝ) (258297855719/1000000000000:ℝ) (78195801803/500000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_4 (K : ℝ) (h1 : (21/20:ℝ) ≤ K) (h2 : K ≤ (17/16:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_21_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_17_16
  exact D_box 1 K (76989320579/125000000000:ℝ) (31802798771/125000000000:ℝ) (153650828479/1000000000000:ℝ) (256351580581/1000000000000:ℝ) (77507339831/500000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_5 (K : ℝ) (h1 : (17/16:ℝ) ≤ K) (h2 : K ≤ (43/40:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_17_16
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_43_40
  exact D_box 1 K (306373125517/500000000000:ℝ) (50502041097/200000000000:ℝ) (19037515213/125000000000:ℝ) (254422434509/1000000000000:ℝ) (150049741/976562500:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_6 (K : ℝ) (h1 : (43/40:ℝ) ≤ K) (h2 : K ≤ (11/10:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_43_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_11_10
  exact D_box 1 K (75810100699/125000000000:ℝ) (62184020851/250000000000:ℝ) (149637320873/1000000000000:ℝ) (126255126799/500000000000:ℝ) (152300236141/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_7 (K : ℝ) (h1 : (11/10:ℝ) ≤ K) (h2 : K ≤ (9/8:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_11_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_9_8
  exact D_box 1 K (300154442761/500000000000:ℝ) (61256973719/250000000000:ℝ) (3675628577/25000000000:ℝ) (15546008743/62500000000:ℝ) (149637453157/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_8 (K : ℝ) (h1 : (9/8:ℝ) ≤ K) (h2 : K ≤ (23/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_9_8
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_23_20
  exact D_box 1 K (297114429043/500000000000:ℝ) (30173048357/125000000000:ℝ) (72231287179/500000000000:ℝ) (30628495117/125000000000:ℝ) (36756323873/250000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_9 (K : ℝ) (h1 : (23/20:ℝ) ≤ K) (h2 : K ≤ (47/40:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_23_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_47_40
  exact D_box 1 K (11764782431/20000000000:ℝ) (11890216569/50000000000:ℝ) (141948621773/1000000000000:ℝ) (241384463843/1000000000000:ℝ) (5778509977/40000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_10 (K : ℝ) (h1 : (47/40:ℝ) ≤ K) (h2 : K ≤ (6/5:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_47_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_6_5
  exact D_box 1 K (582338104557/1000000000000:ℝ) (117143262511/500000000000:ℝ) (139482312927/1000000000000:ℝ) (237804420787/1000000000000:ℝ) (141948822253/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_11 (K : ℝ) (h1 : (6/5:ℝ) ≤ K) (h2 : K ≤ (49/40:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_6_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_49_40
  exact D_box 1 K (576524265523/1000000000000:ℝ) (230829788399/1000000000000:ℝ) (137062695563/1000000000000:ℝ) (58571657129/250000000000:ℝ) (34870635467/250000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_12 (K : ℝ) (h1 : (49/40:ℝ) ≤ K) (h2 : K ≤ (5/4:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_49_40
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_5_4
  exact D_box 1 K (285398046019/500000000000:ℝ) (227432965669/1000000000000:ℝ) (33672209277/250000000000:ℝ) (230829907819/1000000000000:ℝ) (68531478141/500000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_13 (K : ℝ) (h1 : (5/4:ℝ) ≤ K) (h2 : K ≤ (13/10:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_5_4
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_13_10
  exact D_box 1 K (69948854309/125000000000:ℝ) (220814553297/1000000000000:ℝ) (130074762621/1000000000000:ℝ) (227433103047/1000000000000:ℝ) (67344566617/500000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_14 (K : ℝ) (h1 : (13/10:ℝ) ≤ K) (h2 : K ≤ (27/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_13_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_27_20
  exact D_box 1 K (548710794231/1000000000000:ℝ) (214422493661/1000000000000:ℝ) (125633007063/1000000000000:ℝ) (220814733529/1000000000000:ℝ) (32518785443/250000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_15 (K : ℝ) (h1 : (27/20:ℝ) ≤ K) (h2 : K ≤ (7/5:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_27_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_7_5
  exact D_box 1 K (269072432201/500000000000:ℝ) (6507760593/31250000000:ℝ) (60678388613/500000000000:ℝ) (214422727571/1000000000000:ℝ) (125633487969/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_16 (K : ℝ) (h1 : (7/5:ℝ) ≤ K) (h2 : K ≤ (29/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_7_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_29_20
  exact D_box 1 K (263941175893/500000000000:ℝ) (50570993427/250000000000:ℝ) (58619778451/500000000000:ℝ) (208248639507/1000000000000:ℝ) (24271476373/200000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_17 (K : ℝ) (h1 : (29/20:ℝ) ≤ K) (h2 : K ≤ (3/2:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_29_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_3_2
  exact D_box 1 K (517912960597/1000000000000:ℝ) (39304320199/200000000000:ℝ) (56637547629/500000000000:ℝ) (2528554453/12500000000:ℝ) (7327519433/62500000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_18 (K : ℝ) (h1 : (3/2:ℝ) ≤ K) (h2 : K ≤ (31/20:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_3_2
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_31_20
  exact D_box 1 K (508226776811/1000000000000:ℝ) (190953729593/1000000000000:ℝ) (109457395641/1000000000000:ℝ) (196522083659/1000000000000:ℝ) (14159503551/125000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_19 (K : ℝ) (h1 : (31/20:ℝ) ≤ K) (h2 : K ≤ (8/5:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_31_20
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_8_5
  exact D_box 1 K (19952570127/40000000000:ℝ) (18557316141/100000000000:ℝ) (52890352469/500000000000:ℝ) (4773858341/25000000000:ℝ) (109458542221/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_20 (K : ℝ) (h1 : (8/5:ℝ) ≤ K) (h2 : K ≤ (17/10:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_8_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_17_10
  exact D_box 1 K (96154749073/200000000000:ℝ) (43836634189/250000000000:ℝ) (9882849449/100000000000:ℝ) (185573911587/1000000000000:ℝ) (52891052153/500000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_21 (K : ℝ) (h1 : (17/10:ℝ) ≤ K) (h2 : K ≤ (9/5:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_17_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_9_5
  exact D_box 1 K (463721861801/1000000000000:ℝ) (82894781401/500000000000:ℝ) (46188465791/500000000000:ℝ) (175347669527/1000000000000:ℝ) (98830540387/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_22 (K : ℝ) (h1 : (9/5:ℝ) ≤ K) (h2 : K ≤ (19/10:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_9_5
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_19_10
  exact D_box 1 K (111898508177/250000000000:ℝ) (39213512481/250000000000:ℝ) (86387769471/1000000000000:ℝ) (165791229997/1000000000000:ℝ) (92379855789/1000000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1_23 (K : ℝ) (h1 : (19/10:ℝ) ≤ K) (h2 : K ≤ (2:ℝ)) : 0 ≤ Dfun 1 K := by
  obtain ⟨_, _, _, u1, _, u2⟩ := P_19_10
  obtain ⟨l0, _, l1, _, l2, _⟩ := P_2_1
  exact D_box 1 K (108082577761/250000000000:ℝ) (74247733283/500000000000:ℝ) (8082577761/100000000000:ℝ) (31371289619/200000000000:ℝ) (21597966269/250000000000:ℝ) (1:ℝ) (1:ℝ)
    (le_trans l0 (J_anti 0 h2)) (le_trans l1 (J_anti 1 h2)) (le_trans (J_anti 1 h1) u1)
    (le_trans l2 (J_anti 2 h2)) (le_trans (J_anti 2 h1) u2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma DR1 (K : ℝ) (h0 : (1:ℝ) ≤ K) (h1 : K ≤ (2:ℝ)) : 0 ≤ Dfun 1 K := by
  rcases le_total K (81/80:ℝ) with c0 | c0
  · exact DR1_0 K h0 c0
  rcases le_total K (41/40:ℝ) with c1 | c1
  · exact DR1_1 K c0 c1
  rcases le_total K (83/80:ℝ) with c2 | c2
  · exact DR1_2 K c1 c2
  rcases le_total K (21/20:ℝ) with c3 | c3
  · exact DR1_3 K c2 c3
  rcases le_total K (17/16:ℝ) with c4 | c4
  · exact DR1_4 K c3 c4
  rcases le_total K (43/40:ℝ) with c5 | c5
  · exact DR1_5 K c4 c5
  rcases le_total K (11/10:ℝ) with c6 | c6
  · exact DR1_6 K c5 c6
  rcases le_total K (9/8:ℝ) with c7 | c7
  · exact DR1_7 K c6 c7
  rcases le_total K (23/20:ℝ) with c8 | c8
  · exact DR1_8 K c7 c8
  rcases le_total K (47/40:ℝ) with c9 | c9
  · exact DR1_9 K c8 c9
  rcases le_total K (6/5:ℝ) with c10 | c10
  · exact DR1_10 K c9 c10
  rcases le_total K (49/40:ℝ) with c11 | c11
  · exact DR1_11 K c10 c11
  rcases le_total K (5/4:ℝ) with c12 | c12
  · exact DR1_12 K c11 c12
  rcases le_total K (13/10:ℝ) with c13 | c13
  · exact DR1_13 K c12 c13
  rcases le_total K (27/20:ℝ) with c14 | c14
  · exact DR1_14 K c13 c14
  rcases le_total K (7/5:ℝ) with c15 | c15
  · exact DR1_15 K c14 c15
  rcases le_total K (29/20:ℝ) with c16 | c16
  · exact DR1_16 K c15 c16
  rcases le_total K (3/2:ℝ) with c17 | c17
  · exact DR1_17 K c16 c17
  rcases le_total K (31/20:ℝ) with c18 | c18
  · exact DR1_18 K c17 c18
  rcases le_total K (8/5:ℝ) with c19 | c19
  · exact DR1_19 K c18 c19
  rcases le_total K (17/10:ℝ) with c20 | c20
  · exact DR1_20 K c19 c20
  rcases le_total K (9/5:ℝ) with c21 | c21
  · exact DR1_21 K c20 c21
  rcases le_total K (19/10:ℝ) with c22 | c22
  · exact DR1_22 K c21 c22
  exact DR1_23 K c22 h1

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

lemma D_zero (K : ℝ) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) : 0 ≤ Dfun 0 K := by
  obtain ⟨l0, _, l1, _, _, _⟩ := P_1_1
  obtain ⟨_, u0, _, u1, _, _⟩ := P_0_1
  have a0 := le_trans l0 (J_anti 0 hK1)
  have a1 := le_trans l1 (J_anti 1 hK1)
  have b0 := le_trans (J_anti 0 hK0) u0
  have b1 := le_trans (J_anti 1 hK0) u1
  have c : (13 / 100 : ℝ) ≤ J 0 K - J 1 K := by linarith
  have d : (1 / 4 : ℝ) ≤ J 1 K := by linarith
  have e := mul_le_mul d c (by norm_num) (by linarith)
  unfold Dfun
  nlinarith

/-- The Poisson-limit second-order coefficient is at least `1/1000`. -/
lemma phi_ge (p K R : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hRK : R ≤ K) (hK : K ≤ R + 1) :
    1 / 1000 ≤ p ^ 2 / 2 * J 0 K + (1 - 2 * p + R * p + p ^ 2 / 2) * J 1 K
      + R * (p / 2 - 3 / 2) * J 2 K := by
  have hD : 0 ≤ Dfun R K := by
    rcases le_total K 1 with hK1 | hK1
    · exact D_chord K R 0 K hR0 hRK (D_zero K (by linarith) hK1) (DRK K (by linarith) hK1)
    · exact D_chord K R (K - 1) 1 (by linarith) hR1 (DRKm1 K hK1 (by linarith))
        (DR1 K hK1 (by linarith))
  have hα := J0_pos K
  have h1 := J_nonneg 1 K
  unfold Dfun at hD
  have key : 4 * ((J 0 K + J 1 K) / 2) * (p ^ 2 / 2 * J 0 K + (1 - 2 * p + R * p + p ^ 2 / 2) * J 1 K
      + R * (p / 2 - 3 / 2) * J 2 K - 1 / 1000)
      = (2 * ((J 0 K + J 1 K) / 2) * p + ((R - 2) * J 1 K + R * J 2 K / 2)) ^ 2
        + (4 * ((J 0 K + J 1 K) / 2) * (J 1 K - 3 / 2 * R * J 2 K - 1 / 1000)
          - ((R - 2) * J 1 K + R * J 2 K / 2) ^ 2) := by ring
  have : 0 ≤ 4 * ((J 0 K + J 1 K) / 2) * (p ^ 2 / 2 * J 0 K + (1 - 2 * p + R * p + p ^ 2 / 2) * J 1 K
      + R * (p / 2 - 3 / 2) * J 2 K - 1 / 1000) := by
    rw [key]; exact add_nonneg (sq_nonneg _) hD
  have := (mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < 4 * ((J 0 K + J 1 K) / 2))).1 this
  linarith

end OfflineStochMatch.Attenuation.PhiEps


namespace OfflineStochMatch.Attenuation.SmallProof

/-- `e^x ≤ 1 + x + x²/2 + x³` on `[0,1]`. -/
lemma exp_le_cubic (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 := by
  have h := Real.exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith [pow_nonneg h0 3]

lemma exp_le_two (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have := exp_le_cubic x h0 (by linarith)
  nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]

/-- `e^{-y} ≤ 1 - y + y²/2` for `y ≥ 0`. -/
lemma exp_neg_le_quad (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h3 : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    have := Real.sum_le_exp_of_nonneg hy 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this; linarith
  have hpos : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  have hprod : 1 ≤ Real.exp y * (1 - y + y ^ 2 / 2) := by
    have : (1 + y + y ^ 2 / 2 + y ^ 3 / 6) * (1 - y + y ^ 2 / 2) ≥ 1 := by
      nlinarith [pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5]
    nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le]
  have he : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have hey := Real.exp_pos y
  have hen := Real.exp_pos (-y)
  nlinarith [mul_le_mul_of_nonneg_left hprod hen.le]

/-- `e^{-x-x²} ≤ 1 - x` on `[0, 1/2]`. -/
lemma exp_neg_sq_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) : Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
  have := exp_neg_le_quad (x + x ^ 2) (by positivity)
  have h2 : x ^ 2 * (-1 / 2 + x + x ^ 2 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by nlinarith)
  nlinarith

/-- The survival product is close to its Poisson replacement when all edges are small. -/
lemma prod_ratio {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (ε v Kc : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ε ∧ 0 ≤ p g ∧ p g ≤ 1)
    (hS : ∑ g ∈ E, a g / (1 - p g * a g / 2) ≤ 2) :
    (1 - 3 * ε) * Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc)))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ (1 + 3 * ε) * Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))) := by
  set S := ∑ g ∈ E, a g / (1 - p g * a g / 2) with hSdef
  set A := ∑ g ∈ E, a g with hA
  have hq : ∀ g ∈ E, 0 < 1 - p g * a g / 2 := by
    intro g hg; obtain ⟨h1, h2, h3, h4⟩ := h g hg; nlinarith
  have hk : ∀ g ∈ E, a g ≤ a g / (1 - p g * a g / 2) ∧
      a g / (1 - p g * a g / 2) - a g ≤ ε / 2 * (a g / (1 - p g * a g / 2)) := by
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    have hqg := hq g hg
    have hk0 : a g / (1 - p g * a g / 2) * (1 - p g * a g / 2) = a g := div_mul_cancel₀ (a g) hqg.ne'
    have hk1 : 0 ≤ a g / (1 - p g * a g / 2) := div_nonneg h1 hqg.le
    constructor
    · rw [le_div_iff₀ hqg]; nlinarith [mul_nonneg (mul_nonneg h3 h1) h1]
    · have : a g / (1 - p g * a g / 2) - a g = p g * a g / 2 * (a g / (1 - p g * a g / 2)) := by
        nlinarith [hk0]
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hk1
  have hAS : A ≤ S := Finset.sum_le_sum fun g hg => (hk g hg).1
  have hSA : S - A ≤ ε / 2 * S := by
    rw [hSdef, hA, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun g hg => (hk g hg).2
  have hA2 : ∑ g ∈ E, (v * a g) ^ 2 ≤ ε * S := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    have := (hk g hg).1
    have hva : v * a g ≤ a g := by nlinarith
    have : (v * a g) ^ 2 ≤ ε * a g := by nlinarith [mul_nonneg hv0 h1]
    nlinarith
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun g hg => (h g hg).1) hAS
  -- upper bound
  have hup : ∏ g ∈ E, (1 - v * a g) ≤ Real.exp (-(v * A)) := by
    rw [hA, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro g hg; obtain ⟨h1, h2, h3, h4⟩ := h g hg; nlinarith
    · intro g _; exact Real.one_sub_le_exp_neg _
  have hlo : Real.exp (-(v * A + ∑ g ∈ E, (v * a g) ^ 2)) ≤ ∏ g ∈ E, (1 - v * a g) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro g _; exact (Real.exp_pos _).le
    · intro g hg; obtain ⟨h1, h2, h3, h4⟩ := h g hg
      exact exp_neg_sq_le (v * a g) (mul_nonneg hv0 h1) (by nlinarith)
  have hsplit : ∀ t, Real.exp (-(v * Kc)) * Real.exp (-(v * S) + t)
      = Real.exp (-(v * (S + Kc))) * Real.exp t := by
    intro t; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  constructor
  · -- lower
    have e1 : Real.exp (-(v * A + ∑ g ∈ E, (v * a g) ^ 2))
        ≥ Real.exp (-(v * S) + (-(2 * ε))) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hAS hv0]
    have e2 : 1 - 2 * ε ≤ Real.exp (-(2 * ε)) := by
      have := Real.add_one_le_exp (-(2 * ε)); linarith
    have hE := Real.exp_pos (-(v * Kc))
    calc (1 - 3 * ε) * Real.exp (-(v * (S + Kc)))
        ≤ Real.exp (-(v * (S + Kc))) * Real.exp (-(2 * ε)) := by
          nlinarith [Real.exp_pos (-(v * (S + Kc)))]
      _ = Real.exp (-(v * Kc)) * Real.exp (-(v * S) + (-(2 * ε))) := (hsplit _).symm
      _ ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) :=
          mul_le_mul_of_nonneg_left (le_trans e1 hlo) hE.le
  · -- upper
    have e1 : Real.exp (-(v * A)) ≤ Real.exp (-(v * S) + ε) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hSA hv0, mul_le_mul_of_nonneg_left hS hv0]
    have e2 : Real.exp ε ≤ 1 + 2 * ε := exp_le_two ε hε0 (by linarith)
    have hE := Real.exp_pos (-(v * Kc))
    calc Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
        ≤ Real.exp (-(v * Kc)) * Real.exp (-(v * S) + ε) :=
          mul_le_mul_of_nonneg_left (le_trans hup e1) hE.le
      _ = Real.exp (-(v * (S + Kc))) * Real.exp ε := hsplit _
      _ ≤ (1 + 3 * ε) * Real.exp (-(v * (S + Kc))) := by
          nlinarith [Real.exp_pos (-(v * (S + Kc)))]

end OfflineStochMatch.Attenuation.SmallProof


namespace OfflineStochMatch.Attenuation.SmallProof

lemma le_self_of_unit (x J : ℝ) (hx : 0 ≤ x) (hJ : J ≤ 1) : J * x ≤ x := mul_le_of_le_one_left hx hJ

/-- Third-order remainder of the single-edge expansion, in the variables `d = κ - a`,
`e = d - p a²/2`. -/
lemma alg_core (a p d e R K E J0 J1 J2 J3 J4 : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 1000)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ a ^ 2) (he0 : 0 ≤ e) (he1 : e ≤ a ^ 3 / 2) (hde : d = p * a ^ 2 / 2 + e)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (h0 : 0 ≤ J0) (h0' : J0 ≤ 1) (h1 : 0 ≤ J1) (h1' : J1 ≤ 1) (h2 : 0 ≤ J2) (h2' : J2 ≤ 1)
    (h3 : 0 ≤ J3) (h3' : J3 ≤ 1) (h4 : 0 ≤ J4) (h4' : J4 ≤ 1) (k : ℝ) (hkd : k = a + d)
    (hPr0 : 0 ≤ K - R - p * k) (hPr1 : K - R - p * k ≤ 1)
    (r1 : K * J1 = J0 - E) (r2 : K * J2 = 2 * J1 - E)
    (hphi : 1 / 1000 ≤ p ^ 2 / 2 * J0 + (1 - 2 * p + R * p + p ^ 2 / 2) * J1
      + R * (p / 2 - 3 / 2) * J2) :
    a ^ 2 / 1000 - 40 * a ^ 3 ≤
      -E * ((1 + k + k ^ 2 / 2 + k ^ 3) * (1 - a) - 1)
      + p * (k * J0 - a * (J0 + k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3))
      - (K - R - p * k) * (k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3
          - a * (J1 + k * J2 + k ^ 2 * J3 / 2 + k ^ 3 * J4))
      + d * (J0 + R * J1) - k ^ 2 * (1 - p / 2) * (p * J1 + R * J2) := by
  subst hkd
  set k := a + d with hk
  set Pr := K - R - p * k with hPr
  have hk0 : 0 ≤ k := by positivity
  have hid : -E * ((1 + k + k ^ 2 / 2 + k ^ 3) * (1 - a) - 1)
      + p * (k * J0 - a * (J0 + k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3))
      - Pr * (k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3
          - a * (J1 + k * J2 + k ^ 2 * J3 / 2 + k ^ 3 * J4))
      + d * (J0 + R * J1) - k ^ 2 * (1 - p / 2) * (p * J1 + R * J2)
      = a ^ 2 * ((1 - p) / 2 * E + p * (p / 2 * J0 - J1) - (K - R) / 2 * (p * J1 - J2)
          + p / 2 * (J0 + R * J1) - (1 - p / 2) * (p * J1 + R * J2))
        + (-(E * (e + d ^ 2 / 2 + k ^ 3)) + E * (a * k ^ 2 / 2 + a * k ^ 3))
        + (p * (e * J0) - p * (a * d * J1 + a * k ^ 2 * J2 / 2 + a * k ^ 3 * J3))
        + (-(Pr * (e * J1 + d ^ 2 * J2 / 2 + (k ^ 3 - a * k ^ 2 / 2) * J3 - a * k ^ 3 * J4))
            + p * k / 2 * a ^ 2 * (p * J1) - p * k / 2 * a ^ 2 * J2)
        + (e * (J0 + R * J1) - (2 * a * d + d ^ 2) * ((1 - p / 2) * (p * J1 + R * J2))) := by
    rw [hPr, hk, hde]; ring
  have hlead : (1 - p) / 2 * E + p * (p / 2 * J0 - J1) - (K - R) / 2 * (p * J1 - J2)
      + p / 2 * (J0 + R * J1) - (1 - p / 2) * (p * J1 + R * J2)
      = p ^ 2 / 2 * J0 + (1 - 2 * p + R * p + p ^ 2 / 2) * J1 + R * (p / 2 - 3 / 2) * J2 := by
    linear_combination (-(p / 2)) * r1 + (1 / 2) * r2
  rw [hid, hlead]
  clear hid hlead
  -- elementary size bounds
  have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha0 3
  have hk2 : k ≤ 2 * a := by
    have : a ^ 2 ≤ a := by nlinarith
    linarith
  have hkk : k ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have hk3 : k ^ 3 ≤ 8 * a ^ 3 := by
    have := pow_le_pow_left₀ hk0 hk2 3
    have e3 : (2 * a) ^ 3 = 8 * a ^ 3 := by ring
    linarith
  have had : a * d ≤ a ^ 3 := by
    have := mul_le_mul_of_nonneg_left hd1 ha0
    have e3 : a * a ^ 2 = a ^ 3 := by ring
    linarith
  have hd2 : d ^ 2 ≤ a ^ 3 := by
    have := mul_le_mul hd1 hd1 hd0 (sq_nonneg a)
    have e4 : a ^ 2 * a ^ 2 = a * a ^ 3 := by ring
    have : a * a ^ 3 ≤ a ^ 3 := mul_le_of_le_one_left ha3 (by linarith)
    have e5 : d ^ 2 = d * d := by ring
    linarith
  have hak2 : a * k ^ 2 ≤ 4 * a ^ 3 := by
    have := mul_le_mul_of_nonneg_left hkk ha0
    have e3 : a * (4 * a ^ 2) = 4 * a ^ 3 := by ring
    linarith
  have hak3 : a * k ^ 3 ≤ 8 * a ^ 3 := by
    have := mul_le_mul_of_nonneg_left hk3 ha0
    have : a * (8 * a ^ 3) ≤ 8 * a ^ 3 := mul_le_of_le_one_left (by positivity) (by norm_num at ha1 ⊢; linarith)
    linarith
  have hka2 : k * a ^ 2 ≤ 2 * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hk2 (sq_nonneg a)
    have e3 : 2 * a * a ^ 2 = 2 * a ^ 3 := by ring
    linarith
  -- R1
  have X0 : 0 ≤ e + d ^ 2 / 2 + k ^ 3 := by positivity
  have b1a : E * (e + d ^ 2 / 2 + k ^ 3) ≤ e + d ^ 2 / 2 + k ^ 3 := mul_le_of_le_one_left X0 hE1
  have b1b : 0 ≤ E * (a * k ^ 2 / 2 + a * k ^ 3) := by positivity
  -- R2
  have Z0 : 0 ≤ a * d * J1 + a * k ^ 2 * J2 / 2 + a * k ^ 3 * J3 := by positivity
  have b2a : p * (a * d * J1 + a * k ^ 2 * J2 / 2 + a * k ^ 3 * J3)
      ≤ a * d * J1 + a * k ^ 2 * J2 / 2 + a * k ^ 3 * J3 := mul_le_of_le_one_left Z0 hp1
  have b2b : a * d * J1 ≤ a * d := mul_le_of_le_one_right (by positivity) h1'
  have b2c : a * k ^ 2 * J2 ≤ a * k ^ 2 := mul_le_of_le_one_right (by positivity) h2'
  have b2d : a * k ^ 3 * J3 ≤ a * k ^ 3 := mul_le_of_le_one_right (by positivity) h3'
  have b2e : 0 ≤ p * (e * J0) := by positivity
  -- R3
  have B1 : e * J1 ≤ e := mul_le_of_le_one_right he0 h1'
  have B2 : d ^ 2 * J2 ≤ d ^ 2 := mul_le_of_le_one_right (sq_nonneg d) h2'
  have hak : a ≤ k := by linarith only [hk, hd0]
  have hk2n : 0 ≤ k ^ 2 := sq_nonneg k
  have hak2n : 0 ≤ a * k ^ 2 := mul_nonneg ha0 hk2n
  have hk3a : a * k ^ 2 / 2 ≤ k ^ 3 := by
    have h6 := mul_le_mul_of_nonneg_right hak hk2n
    have e3 : k * k ^ 2 = k ^ 3 := by ring
    linarith only [h6, e3, hak2n]
  have B3 : (k ^ 3 - a * k ^ 2 / 2) * J3 ≤ k ^ 3 := by
    have h6 := mul_le_of_le_one_right (sub_nonneg.2 hk3a) h3'
    linarith only [h6, hak2n]
  have B4 : 0 ≤ a * k ^ 3 * J4 := by positivity
  have hB : e * J1 + d ^ 2 * J2 / 2 + (k ^ 3 - a * k ^ 2 / 2) * J3 - a * k ^ 3 * J4
      ≤ e + d ^ 2 / 2 + k ^ 3 := by linarith only [B1, B2, B3, B4]
  have b3a : Pr * (e * J1 + d ^ 2 * J2 / 2 + (k ^ 3 - a * k ^ 2 / 2) * J3 - a * k ^ 3 * J4)
      ≤ e + d ^ 2 / 2 + k ^ 3 := by
    have h6 := mul_le_mul_of_nonneg_left hB hPr0
    have h7 := mul_le_of_le_one_left X0 hPr1
    linarith only [h6, h7]
  have b3b : 0 ≤ p * k / 2 * a ^ 2 * (p * J1) := by positivity
  have hka2n : 0 ≤ k * a ^ 2 := mul_nonneg hk0 (sq_nonneg a)
  have b3c : p * k / 2 * a ^ 2 * J2 ≤ k * a ^ 2 := by
    have h5 : p * k / 2 * a ^ 2 ≤ k * a ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_right hp1 hka2n
      have e6 : p * k / 2 * a ^ 2 = p * (k * a ^ 2) / 2 := by ring
      linarith only [h6, e6, hka2n]
    have h7 := mul_le_of_le_one_right (by positivity : 0 ≤ p * k / 2 * a ^ 2) h2'
    linarith only [h5, h7]
  -- R4
  have b4a : 0 ≤ e * (J0 + R * J1) := by positivity
  have hY : (1 - p / 2) * (p * J1 + R * J2) ≤ 2 := by
    have h6 : p * J1 ≤ 1 := by
      have := mul_le_mul hp1 h1' h1 zero_le_one; linarith only [this]
    have h7 : R * J2 ≤ 1 := by
      have := mul_le_mul hR1 h2' h2 zero_le_one; linarith only [this]
    have h8 : 0 ≤ p * J1 + R * J2 := by positivity
    have h9 : 0 ≤ p / 2 * (p * J1 + R * J2) := by positivity
    have e7 : (1 - p / 2) * (p * J1 + R * J2) = (p * J1 + R * J2) - p / 2 * (p * J1 + R * J2) := by ring
    linarith only [h6, h7, h9, e7]
  have b4b : (2 * a * d + d ^ 2) * ((1 - p / 2) * (p * J1 + R * J2)) ≤ (2 * a * d + d ^ 2) * 2 :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have hphi2 : a ^ 2 / 1000 ≤ a ^ 2 * (p ^ 2 / 2 * J0 + (1 - 2 * p + R * p + p ^ 2 / 2) * J1
      + R * (p / 2 - 3 / 2) * J2) := by
    have h6 := mul_le_mul_of_nonneg_left hphi (sq_nonneg a)
    linarith only [h6]
  have eY : (a * d * J1 + a * k ^ 2 * J2 / 2 + a * k ^ 3 * J3) ≤ a * d + a * k ^ 2 / 2 + a * k ^ 3 := by
    linarith only [b2b, b2c, b2d]
  have e8 : 2 * a * d = 2 * (a * d) := by ring
  have S1 : E * (e + d ^ 2 / 2 + k ^ 3) ≤ 9 * a ^ 3 := by linarith only [b1a, he1, hd2, hk3]
  have S2 : p * (a * d * J1 + a * k ^ 2 * J2 / 2 + a * k ^ 3 * J3) ≤ 11 * a ^ 3 := by
    linarith only [b2a, eY, had, hak2, hak3]
  have S3 : Pr * (e * J1 + d ^ 2 * J2 / 2 + (k ^ 3 - a * k ^ 2 / 2) * J3 - a * k ^ 3 * J4) ≤ 9 * a ^ 3 := by
    linarith only [b3a, he1, hd2, hk3]
  have S4 : p * k / 2 * a ^ 2 * J2 ≤ 2 * a ^ 3 := by linarith only [b3c, hka2]
  have S5 : (2 * a * d + d ^ 2) * ((1 - p / 2) * (p * J1 + R * J2)) ≤ 6 * a ^ 3 := by
    have e9 : (2 * a * d + d ^ 2) * 2 = 4 * (a * d) + 2 * d ^ 2 := by ring
    linarith only [b4b, e9, had, hd2]
  linarith only [hphi2, S1, S2, S3, S4, S5, b1b, b2e, b3b, b4a, ha3]

end OfflineStochMatch.Attenuation.SmallProof


namespace OfflineStochMatch.Attenuation.SmallProof

open OfflineStochMatch.Attenuation.PhiEps

lemma kap_basic (a p ε : ℝ) (ha0 : 0 ≤ a) (haε : a ≤ ε) (hε : ε ≤ 1 / 100) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤ a / (1 - p * a / 2) ∧ a ≤ a / (1 - p * a / 2) ∧ a / (1 - p * a / 2) ≤ 2 * a ∧
      a / (1 - p * a / 2) - a = p * (a / (1 - p * a / 2)) * a / 2 ∧
      a / (1 - p * a / 2) * (1 - ε) ≤ a := by
  have hpa : p * a ≤ ε := by nlinarith
  have hpa0 : 0 ≤ p * a := mul_nonneg hp0 ha0
  have hq : 0 < 1 - p * a / 2 := by linarith
  set κ := a / (1 - p * a / 2) with hκ
  have hκq : κ * (1 - p * a / 2) = a := div_mul_cancel₀ _ hq.ne'
  have hκ0 : 0 ≤ κ := div_nonneg ha0 hq.le
  refine ⟨hκ0, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linear_combination hκq
  · nlinarith

lemma err_mul (Φ Z w B ε : ℝ) (hε : 0 ≤ ε) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (hl : (1 - 3 * ε) * Z ≤ Φ) (hu : Φ ≤ (1 + 3 * ε) * Z) (hw : |w| ≤ B) :
    Z * w - 3 * ε * B ≤ Φ * w := by
  have h1 : |Φ - Z| ≤ 3 * ε := by
    rw [abs_sub_le_iff]; constructor <;> nlinarith
  have h2 := neg_abs_le ((Φ - Z) * w)
  rw [abs_mul] at h2
  have h3 : |Φ - Z| * |w| ≤ 3 * ε * B :=
    mul_le_mul h1 hw (abs_nonneg _) (by positivity)
  linarith

lemma err_mul2 (Y Z β δ B : ℝ) (hY : |Y - Z| ≤ δ) (hβ : |β| ≤ B) (hδ : 0 ≤ δ) :
    Y * β ≤ Z * β + δ * B := by
  have h2 := le_abs_self ((Y - Z) * β)
  rw [abs_mul] at h2
  have h3 : |Y - Z| * |β| ≤ δ * B := mul_le_mul hY hβ (abs_nonneg _) hδ
  linarith

lemma edge_err (ag κg Φg Zg Z ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) (hZ : 0 ≤ Z)
    (hag0 : 0 ≤ ag) (hagk : ag ≤ κg) (hkag : κg * (1 - ε) ≤ ag) (hZg1 : Z ≤ Zg)
    (hZg2 : Zg ≤ (1 + 4 * ε) * Z) (hl : (1 - 3 * ε) * Zg ≤ Φg) (hu : Φg ≤ (1 + 3 * ε) * Zg) :
    |ag * Φg - κg * Z| ≤ 8 * ε * κg * Z := by
  have hκ0 : 0 ≤ κg := le_trans hag0 hagk
  have hZg0 : 0 ≤ Zg := le_trans hZ hZg1
  have l1 := mul_le_mul_of_nonneg_left hl hag0
  have l2 : (1 - 3 * ε) * Z ≤ (1 - 3 * ε) * Zg := mul_le_mul_of_nonneg_left hZg1 (by linarith)
  have l3 := mul_le_mul_of_nonneg_left l2 hag0
  have l4 : κg * (1 - ε) * ((1 - 3 * ε) * Z) ≤ ag * ((1 - 3 * ε) * Z) :=
    mul_le_mul_of_nonneg_right hkag (mul_nonneg (by linarith) hZ)
  have l5 : 0 ≤ κg * Z * ε ^ 2 := by positivity
  have l6 : 0 ≤ ε * κg * Z := by positivity
  have u1 := mul_le_mul_of_nonneg_left hu hag0
  have u2 : ag * ((1 + 3 * ε) * Zg) ≤ κg * ((1 + 3 * ε) * Zg) :=
    mul_le_mul_of_nonneg_right hagk (by positivity)
  have u3 : κg * ((1 + 3 * ε) * Zg) ≤ κg * ((1 + 3 * ε) * ((1 + 4 * ε) * Z)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZg2 (by linarith)) hκ0
  have u4 : κg * Z * ε * (12 * ε - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [abs_sub_le_iff]; constructor
  · linarith
  · linarith

/-- Polynomial moments against `e^{-vK}`. -/
lemma int_poly (K c0 c1 c2 c3 c4 : ℝ) :
    ∫ v in (0 : ℝ)..1, (c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 + c4 * v ^ 4) * Real.exp (-(v * K))
      = c0 * J 0 K + c1 * J 1 K + c2 * J 2 K + c3 * J 3 K + c4 * J 4 K := by
  unfold J
  have h : (fun v : ℝ => (c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 + c4 * v ^ 4) * Real.exp (-(v * K)))
      = fun v => c0 * (v ^ 0 * Real.exp (-(v * K))) + c1 * (v ^ 1 * Real.exp (-(v * K)))
        + c2 * (v ^ 2 * Real.exp (-(v * K))) + c3 * (v ^ 3 * Real.exp (-(v * K)))
        + c4 * (v ^ 4 * Real.exp (-(v * K))) := by
    funext v; ring
  rw [h, intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul]
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

lemma pw1 (Φ v κ af K Kr ε : ℝ) (hε0 : 0 ≤ ε) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hK : K = κ + Kr)
    (hKr : 0 ≤ Kr) (haf0 : 0 ≤ af) (hafκ : af ≤ κ) (hκd : κ - af ≤ κ ^ 2 / 2) (hκ1 : κ ≤ 1)
    (hl : (1 - 3 * ε) * Real.exp (-(v * Kr)) ≤ Φ) (hu : Φ ≤ (1 + 3 * ε) * Real.exp (-(v * Kr))) :
    (κ - af + (-(af * κ)) * v + (-(af * κ ^ 2 / 2)) * v ^ 2 + (-(af * κ ^ 3)) * v ^ 3 + 0 * v ^ 4)
        * Real.exp (-(v * K)) - 3 * ε * κ ^ 2 ≤ Φ * (κ * Real.exp (-(v * κ)) - af) := by
  have hZ' : Real.exp (-(v * Kr)) = Real.exp (-(v * K)) * Real.exp (v * κ) := by
    rw [← Real.exp_add]; congr 1; rw [hK]; ring
  have hee : Real.exp (v * κ) * Real.exp (-(v * κ)) = 1 := by rw [← Real.exp_add]; simp
  set Z := Real.exp (-(v * Kr)) with hZ
  set e := Real.exp (-(v * K)) with he
  set E1 := Real.exp (v * κ) with hE1
  set Em := Real.exp (-(v * κ)) with hEm
  have hκ0 : 0 ≤ κ := le_trans haf0 hafκ
  have hvκ0 : 0 ≤ v * κ := mul_nonneg hv0 hκ0
  have hvκ1 : v * κ ≤ κ := mul_le_of_le_one_left hκ0 hv1
  have hZ0 : 0 ≤ Z := (Real.exp_pos _).le
  have hZ1 : Z ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hv0 hKr; linarith)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hEm1 : Em ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hEm2 : 1 - v * κ ≤ Em := by have := Real.add_one_le_exp (-(v * κ)); linarith
  have hw : |κ * Em - af| ≤ κ ^ 2 := by
    rw [abs_le]; constructor
    · have h1 : κ * (1 - v * κ) ≤ κ * Em := mul_le_mul_of_nonneg_left hEm2 hκ0
      have h2 : κ * (v * κ) ≤ κ * κ := mul_le_mul_of_nonneg_left hvκ1 hκ0
      nlinarith
    · have h1 : κ * Em ≤ κ := mul_le_of_le_one_right hκ0 hEm1
      nlinarith
  have hmain := err_mul Φ Z (κ * Em - af) (κ ^ 2) ε hε0 hZ0 hZ1 hl hu hw
  have hZw : Z * (κ * Em - af) = e * (κ - af * E1) := by
    linear_combination (κ * Em - af) * hZ' + e * κ * hee
  have hE1u : E1 ≤ 1 + v * κ + (v * κ) ^ 2 / 2 + (v * κ) ^ 3 :=
    exp_le_cubic _ hvκ0 (by linarith)
  have h4 : e * (κ - af * (1 + v * κ + (v * κ) ^ 2 / 2 + (v * κ) ^ 3)) ≤ e * (κ - af * E1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) he0
  have h5 : (κ - af + (-(af * κ)) * v + (-(af * κ ^ 2 / 2)) * v ^ 2 + (-(af * κ ^ 3)) * v ^ 3
      + 0 * v ^ 4) * e = e * (κ - af * (1 + v * κ + (v * κ) ^ 2 / 2 + (v * κ) ^ 3)) := by ring
  rw [h5]; linarith

lemma pw2 (Y v κ af K Kr ε Pr : ℝ) (hε0 : 0 ≤ ε) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hK : K = κ + Kr)
    (haf0 : 0 ≤ af) (haf1 : af ≤ 1) (hafκ : af ≤ κ) (hκd : κ - af ≤ κ ^ 2 / 2) (hκ1 : κ ≤ 1) (hPr : 0 ≤ Pr)
    (hY : |Y - Pr * Real.exp (-(v * Kr))| ≤ 8 * ε) :
    Y * (1 - v * af - Real.exp (-(v * κ))) ≤
      Pr * ((0 + (κ - af) * v + (κ ^ 2 / 2 - af * κ) * v ^ 2 + (κ ^ 3 - af * κ ^ 2 / 2) * v ^ 3
        + (-(af * κ ^ 3)) * v ^ 4) * Real.exp (-(v * K))) + 8 * ε * (κ ^ 2 / 2) := by
  have hZ' : Real.exp (-(v * Kr)) = Real.exp (-(v * K)) * Real.exp (v * κ) := by
    rw [← Real.exp_add]; congr 1; rw [hK]; ring
  have hee : Real.exp (v * κ) * Real.exp (-(v * κ)) = 1 := by rw [← Real.exp_add]; simp
  set Z := Real.exp (-(v * Kr)) with hZ
  set e := Real.exp (-(v * K)) with he
  set E1 := Real.exp (v * κ) with hE1
  set Em := Real.exp (-(v * κ)) with hEm
  have hκ0 : 0 ≤ κ := le_trans haf0 hafκ
  have hvκ0 : 0 ≤ v * κ := mul_nonneg hv0 hκ0
  have hvκ1 : v * κ ≤ κ := mul_le_of_le_one_left hκ0 hv1
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hEm2 : 1 - v * κ ≤ Em := by have := Real.add_one_le_exp (-(v * κ)); linarith
  have hEm3 : Em ≤ 1 - v * κ + (v * κ) ^ 2 / 2 := exp_neg_le_quad _ hvκ0
  have hβ : |1 - v * af - Em| ≤ κ ^ 2 / 2 := by
    rw [abs_le]; constructor
    · have h1 : (v * κ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hvκ0 hvκ1 2
      have h2 : 0 ≤ v * (κ - af) := mul_nonneg hv0 (by linarith)
      nlinarith
    · have h1 : v * (κ - af) ≤ κ - af := mul_le_of_le_one_left (by linarith) hv1
      nlinarith
  have hmain := err_mul2 Y (Pr * Z) (1 - v * af - Em) (8 * ε) (κ ^ 2 / 2) hY hβ (by positivity)
  have hZb : Pr * Z * (1 - v * af - Em) = Pr * (e * (E1 * (1 - v * af) - 1)) := by
    linear_combination Pr * (1 - v * af - Em) * hZ' - Pr * e * hee
  have hE1u : E1 ≤ 1 + v * κ + (v * κ) ^ 2 / 2 + (v * κ) ^ 3 :=
    exp_le_cubic _ hvκ0 (by linarith)
  have hva : 0 ≤ 1 - v * af := by nlinarith
  have h3 : E1 * (1 - v * af) ≤ (1 + v * κ + (v * κ) ^ 2 / 2 + (v * κ) ^ 3) * (1 - v * af) :=
    mul_le_mul_of_nonneg_right hE1u hva
  have h4 : e * (E1 * (1 - v * af) - 1)
      ≤ e * ((1 + v * κ + (v * κ) ^ 2 / 2 + (v * κ) ^ 3) * (1 - v * af) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) he0
  have h5 := mul_le_mul_of_nonneg_left h4 hPr
  have h6 : (0 + (κ - af) * v + (κ ^ 2 / 2 - af * κ) * v ^ 2 + (κ ^ 3 - af * κ ^ 2 / 2) * v ^ 3
        + (-(af * κ ^ 3)) * v ^ 4) * e
      = e * ((1 + v * κ + (v * κ) ^ 2 / 2 + (v * κ) ^ 3) * (1 - v * af) - 1) := by ring
  rw [h6]; linarith

lemma pwA (Φ1 κ af K Kr ε : ℝ) (hε0 : 0 ≤ ε) (hK : K = κ + Kr) (hKr : 0 ≤ Kr)
    (haf0 : 0 ≤ af) (haf1 : af ≤ 1) (hafκ : af ≤ κ) (hκd : κ - af ≤ κ ^ 2 / 2) (hκ1 : κ ≤ 1)
    (hl : (1 - 3 * ε) * Real.exp (-Kr) ≤ Φ1) (hu : Φ1 ≤ (1 + 3 * ε) * Real.exp (-Kr)) :
    -Real.exp (-K) * ((1 + κ + κ ^ 2 / 2 + κ ^ 3) * (1 - af) - 1) - 3 * ε * (κ ^ 2 / 2)
      ≤ -Φ1 * (1 - af - Real.exp (-κ)) := by
  have hZ' : Real.exp (-Kr) = Real.exp (-K) * Real.exp κ := by
    rw [← Real.exp_add]; congr 1; rw [hK]; ring
  have hee : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add]; simp
  set Z := Real.exp (-Kr) with hZ
  set e := Real.exp (-K) with he
  set E1 := Real.exp κ with hE1
  set Em := Real.exp (-κ) with hEm
  have hκ0 : 0 ≤ κ := le_trans haf0 hafκ
  have hZ0 : 0 ≤ Z := (Real.exp_pos _).le
  have hZ1 : Z ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hEm2 : 1 - κ ≤ Em := by have := Real.add_one_le_exp (-κ); linarith
  have hEm3 : Em ≤ 1 - κ + κ ^ 2 / 2 := exp_neg_le_quad _ hκ0
  have hx : |Em - 1 + af| ≤ κ ^ 2 / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hmain := err_mul Φ1 Z (Em - 1 + af) (κ ^ 2 / 2) ε hε0 hZ0 hZ1 hl hu hx
  have hZx : Z * (Em - 1 + af) = e * (1 - E1 * (1 - af)) := by
    linear_combination (Em - 1 + af) * hZ' + e * hee
  have hE1u : E1 ≤ 1 + κ + κ ^ 2 / 2 + κ ^ 3 := exp_le_cubic _ hκ0 hκ1
  have h3 : E1 * (1 - af) ≤ (1 + κ + κ ^ 2 / 2 + κ ^ 3) * (1 - af) :=
    mul_le_mul_of_nonneg_right hE1u (by linarith)
  have h4 : e * (1 - (1 + κ + κ ^ 2 / 2 + κ ^ 3) * (1 - af)) ≤ e * (1 - E1 * (1 - af)) :=
    mul_le_mul_of_nonneg_left (by linarith) he0
  have h5 : -Φ1 * (1 - af - Em) = Φ1 * (Em - 1 + af) := by ring
  rw [h5]; linarith

lemma Y_bound {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (ε v Kc Rc : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ε ∧ 0 ≤ p g ∧ p g ≤ 1)
    (hS : ∑ g ∈ E, a g / (1 - p g * a g / 2) ≤ 2) (hKc : 0 ≤ Kc) (hKR : 0 ≤ Kc - Rc)
    (hP : ∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) ≤ 1) :
    |Real.exp (-(v * Kc)) * ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
        + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      - (∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc))
        * Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc)))| ≤ 8 * ε := by
  obtain ⟨hl, hu⟩ := prod_ratio E a p ε v Kc hε0 hε hv0 hv1 h hS
  set S := ∑ g ∈ E, a g / (1 - p g * a g / 2) with hSdef
  set Z := Real.exp (-(v * (S + Kc))) with hZ
  have hZ0 : 0 ≤ Z := (Real.exp_pos _).le
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun g hg => by
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    exact (kap_basic (a g) (p g) ε h1 h2 hε h3 h4).1)
  have hZ1 : Z ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hv0 (add_nonneg hS0 hKc); linarith)
  have hg : ∀ g ∈ E, |p g * a g * (Real.exp (-(v * Kc)) * ∏ x ∈ E.erase g, (1 - v * a x))
      - p g * (a g / (1 - p g * a g / 2)) * Z|
      ≤ 8 * ε * (p g * (a g / (1 - p g * a g / 2))) := by
    intro g hgE
    obtain ⟨h1, h2, h3, h4⟩ := h g hgE
    have hsub : ∀ x ∈ E.erase g, 0 ≤ a x ∧ a x ≤ ε ∧ 0 ≤ p x ∧ p x ≤ 1 :=
      fun x hx => h x (Finset.mem_of_mem_erase hx)
    have hsplitS : ∑ x ∈ E.erase g, a x / (1 - p x * a x / 2) + a g / (1 - p g * a g / 2) = S :=
      Finset.sum_erase_add E _ hgE
    obtain ⟨κ0, hak, hk2, -, hk1⟩ := kap_basic (a g) (p g) ε h1 h2 hε h3 h4
    have hSg : ∑ x ∈ E.erase g, a x / (1 - p x * a x / 2) ≤ 2 := by linarith
    obtain ⟨hl', hu'⟩ := prod_ratio (E.erase g) a p ε v Kc hε0 hε hv0 hv1 hsub hSg
    set κg := a g / (1 - p g * a g / 2) with hκg
    set Sg := ∑ x ∈ E.erase g, a x / (1 - p x * a x / 2) with hSgdef
    have hZg : Real.exp (-(v * (Sg + Kc))) = Z * Real.exp (v * κg) := by
      rw [hZ, ← Real.exp_add]; congr 1; rw [← hsplitS]; ring
    have hvk0 : 0 ≤ v * κg := mul_nonneg hv0 κ0
    have hvk1 : v * κg ≤ κg := mul_le_of_le_one_left κ0 hv1
    have he1 : 1 ≤ Real.exp (v * κg) := Real.one_le_exp hvk0
    have he2 : Real.exp (v * κg) ≤ 1 + 4 * ε := by
      have := exp_le_two (v * κg) hvk0 (by linarith)
      linarith
    have hZg1 : Z ≤ Real.exp (-(v * (Sg + Kc))) := by
      rw [hZg]; nlinarith
    have hZg2 : Real.exp (-(v * (Sg + Kc))) ≤ (1 + 4 * ε) * Z := by
      rw [hZg]; nlinarith
    have hE := edge_err (a g) κg _ _ Z ε hε0 hε hZ0 h1 hak hk1 hZg1 hZg2 hl' hu'
    have hrw : p g * a g * (Real.exp (-(v * Kc)) * ∏ x ∈ E.erase g, (1 - v * a x)) - p g * κg * Z
        = p g * (a g * (Real.exp (-(v * Kc)) * ∏ x ∈ E.erase g, (1 - v * a x)) - κg * Z) := by ring
    rw [hrw, abs_mul, abs_of_nonneg h3]
    have h5 := mul_le_mul_of_nonneg_left hE h3
    have h6 : p g * (8 * ε * κg * Z) ≤ 8 * ε * (p g * κg) := by
      have : 0 ≤ 8 * ε * (p g * κg) := by positivity
      nlinarith
    linarith
  set Φ := Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) with hΦ
  have hdecomp : Real.exp (-(v * Kc)) * ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
        + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      - (∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc)) * Z
      = (Kc - Rc) * (Φ - Z) + ∑ g ∈ E, (p g * a g * (Real.exp (-(v * Kc)) * ∏ x ∈ E.erase g, (1 - v * a x))
          - p g * (a g / (1 - p g * a g / 2)) * Z) := by
    have e1 : Real.exp (-(v * Kc)) * ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)
        = ∑ g ∈ E, p g * a g * (Real.exp (-(v * Kc)) * ∏ x ∈ E.erase g, (1 - v * a x)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
    have e2 : (∑ g ∈ E, p g * (a g / (1 - p g * a g / 2))) * Z
        = ∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) * Z := Finset.sum_mul _ _ _
    rw [Finset.sum_sub_distrib, ← e1, ← e2, hΦ]; ring
  rw [hdecomp]
  have hA : |(Kc - Rc) * (Φ - Z)| ≤ (Kc - Rc) * (3 * ε) := by
    rw [abs_mul, abs_of_nonneg hKR]
    apply mul_le_mul_of_nonneg_left _ hKR
    rw [abs_sub_le_iff]; constructor <;> nlinarith
  have hB : |∑ g ∈ E, (p g * a g * (Real.exp (-(v * Kc)) * ∏ x ∈ E.erase g, (1 - v * a x))
          - p g * (a g / (1 - p g * a g / 2)) * Z)|
      ≤ 8 * ε * ∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hg
  have hT := abs_add_le ((Kc - Rc) * (Φ - Z)) (∑ g ∈ E, (p g * a g * (Real.exp (-(v * Kc)) *
      ∏ x ∈ E.erase g, (1 - v * a x)) - p g * (a g / (1 - p g * a g / 2)) * Z))
  nlinarith

lemma J_le_one (k : ℕ) (K : ℝ) (hK : 0 ≤ K) : J k K ≤ 1 := by
  have h1 := J_anti k hK
  rw [J_at_zero] at h1
  have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  linarith

lemma I1_bound {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (af κ K Kc : ℝ)
    (hAE : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ (1 / 100000 : ℝ) ∧ 0 ≤ p g ∧ p g ≤ 1)
    (hS2 : ∑ g ∈ E, a g / (1 - p g * a g / 2) ≤ 2)
    (hKeq : K = κ + (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
    (hKr0 : 0 ≤ ∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc)
    (hf0 : 0 ≤ af) (haκ : af ≤ κ) (hκd' : κ - af ≤ κ ^ 2 / 2) (hκ1 : κ ≤ 1) :
    (κ - af) * J 0 K + (-(af * κ)) * J 1 K + (-(af * κ ^ 2 / 2)) * J 2 K
      + (-(af * κ ^ 3)) * J 3 K + 0 * J 4 K - 3 * (1 / 100000) * κ ^ 2
      ≤ ∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) *
          (κ * Real.exp (-(v * κ)) - af) := by
  have hε0 : (0 : ℝ) ≤ 1 / 100000 := by norm_num
  have hε1 : (1 / 100000 : ℝ) ≤ 1 / 100 := by norm_num
  have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (κ - af + (-(af * κ)) * v + (-(af * κ ^ 2 / 2)) * v ^ 2 + (-(af * κ ^ 3)) * v ^ 3
        + 0 * v ^ 4) * Real.exp (-(v * K)) - 3 * (1 / 100000) * κ ^ 2
      ≤ Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) * (κ * Real.exp (-(v * κ)) - af) := by
    intro v hv
    obtain ⟨hl, hu⟩ := prod_ratio E a p (1 / 100000) v Kc hε0 hε1 hv.1 hv.2 hAE hS2
    exact pw1 _ v κ af K _ (1 / 100000) hε0 hv.1 hv.2 hKeq hKr0 hf0 haκ hκd' hκ1 hl hu
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) hpt
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), int_poly,
    intervalIntegral.integral_const] at hmono
  have e1 : ((1 : ℝ) - 0) • (3 * (1 / 100000) * κ ^ 2) = 3 * (1 / 100000) * κ ^ 2 := by simp
  rw [e1] at hmono; exact hmono

lemma I2_bound {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (af κ K Kc Rc : ℝ)
    (hAE : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ (1 / 100000 : ℝ) ∧ 0 ≤ p g ∧ p g ≤ 1)
    (hS2 : ∑ g ∈ E, a g / (1 - p g * a g / 2) ≤ 2)
    (hKeq : K = κ + (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
    (hKc0 : 0 ≤ Kc) (hKR : 0 ≤ Kc - Rc)
    (hPr0 : 0 ≤ ∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc))
    (hPr1 : ∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) ≤ 1)
    (hf0 : 0 ≤ af) (haf1 : af ≤ 1) (haκ : af ≤ κ) (hκd' : κ - af ≤ κ ^ 2 / 2) (hκ1 : κ ≤ 1) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
            + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
          (1 - v * af - Real.exp (-(v * κ))))
      ≤ (∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc)) *
          (0 * J 0 K + (κ - af) * J 1 K + (κ ^ 2 / 2 - af * κ) * J 2 K
            + (κ ^ 3 - af * κ ^ 2 / 2) * J 3 K + (-(af * κ ^ 3)) * J 4 K)
        + 8 * (1 / 100000) * (κ ^ 2 / 2) := by
  have hε0 : (0 : ℝ) ≤ 1 / 100000 := by norm_num
  have hε1 : (1 / 100000 : ℝ) ≤ 1 / 100 := by norm_num
  have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-(v * Kc)) *
        ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
          + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
        (1 - v * af - Real.exp (-(v * κ)))
      ≤ (∑ g ∈ E, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc)) *
          ((0 + (κ - af) * v + (κ ^ 2 / 2 - af * κ) * v ^ 2 + (κ ^ 3 - af * κ ^ 2 / 2) * v ^ 3
            + (-(af * κ ^ 3)) * v ^ 4) * Real.exp (-(v * K)))
        + 8 * (1 / 100000) * (κ ^ 2 / 2) := by
    intro v hv
    have hY := Y_bound E a p (1 / 100000) v Kc Rc hε0 hε1 hv.1 hv.2 hAE hS2 hKc0 hKR hPr1
    exact pw2 _ v κ af K _ (1 / 100000) _ hε0 hv.1 hv.2 hKeq hf0 haf1 haκ hκd' hκ1 hPr0 hY
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) hpt
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    int_poly, intervalIntegral.integral_const] at hmono
  have e1 : ((1 : ℝ) - 0) • (8 * (1 / 100000) * (κ ^ 2 / 2)) = 8 * (1 / 100000) * (κ ^ 2 / 2) := by
    simp
  rw [e1] at hmono; exact hmono

lemma A1_bound {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (af κ K Kc : ℝ)
    (hAE : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ (1 / 100000 : ℝ) ∧ 0 ≤ p g ∧ p g ≤ 1)
    (hS2 : ∑ g ∈ E, a g / (1 - p g * a g / 2) ≤ 2)
    (hKeq : K = κ + (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
    (hKr0 : 0 ≤ ∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc)
    (hf0 : 0 ≤ af) (haf1 : af ≤ 1) (haκ : af ≤ κ) (hκd' : κ - af ≤ κ ^ 2 / 2) (hκ1 : κ ≤ 1) :
    -Real.exp (-K) * ((1 + κ + κ ^ 2 / 2 + κ ^ 3) * (1 - af) - 1) - 3 * (1 / 100000) * (κ ^ 2 / 2)
      ≤ -(Real.exp (-Kc) * (∏ g ∈ E, (1 - a g))) * (1 - af - Real.exp (-κ)) := by
  have hε0 : (0 : ℝ) ≤ 1 / 100000 := by norm_num
  have hε1 : (1 / 100000 : ℝ) ≤ 1 / 100 := by norm_num
  obtain ⟨hl, hu⟩ := prod_ratio E a p (1 / 100000) 1 Kc hε0 hε1 zero_le_one le_rfl hAE hS2
  simp only [one_mul] at hl hu
  exact pwA _ κ af K _ (1 / 100000) hε0 hKeq hKr0 hf0 haf1 haκ hκd' hκ1 hl hu

lemma moments (K R : ℝ) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * R)) = J 0 K + R * J 1 K ∧
    (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * R)) = J 1 K + R * J 2 K ∧
    (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))) = J 1 K := by
  refine ⟨?_, ?_, ?_⟩
  · calc _ = ∫ v in (0 : ℝ)..1, (1 + R * v + 0 * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4) * Real.exp (-(v * K)) := by
          congr 1; funext v; ring
      _ = _ := by rw [int_poly]; ring
  · calc _ = ∫ v in (0 : ℝ)..1, (0 + 1 * v + R * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4) * Real.exp (-(v * K)) := by
          congr 1; funext v; ring
      _ = _ := by rw [int_poly]; ring
  · calc _ = ∫ v in (0 : ℝ)..1, (0 + 1 * v + 0 * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4) * Real.exp (-(v * K)) := by
          congr 1; funext v; ring
      _ = _ := by rw [int_poly]; ring

/-- Scalar assembly of the small-edge estimate. -/
lemma assemble (af pf κ K R A1 I1 I2 : ℝ) (hf0 : 0 ≤ af) (hf1 : af ≤ 1 / 100000) (hf2 : 0 ≤ pf)
    (hf3 : pf ≤ 1) (κ0 : 0 ≤ κ) (haκ : af ≤ κ) (hκ2a : κ ≤ 2 * af) (hκd : κ - af = pf * κ * af / 2)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hK0 : 0 ≤ K) (hRK : R ≤ K) (hKR1 : K ≤ R + 1)
    (hPr0 : 0 ≤ K - R - pf * κ) (hPr1 : K - R - pf * κ ≤ 1)
    (hA1 : -Real.exp (-K) * ((1 + κ + κ ^ 2 / 2 + κ ^ 3) * (1 - af) - 1)
      - 3 * (1 / 100000) * (κ ^ 2 / 2) ≤ A1)
    (hI1 : (κ - af) * J 0 K + (-(af * κ)) * J 1 K + (-(af * κ ^ 2 / 2)) * J 2 K
      + (-(af * κ ^ 3)) * J 3 K + 0 * J 4 K - 3 * (1 / 100000) * κ ^ 2 ≤ I1)
    (hI2 : I2 ≤ (K - R - pf * κ) *
          (0 * J 0 K + (κ - af) * J 1 K + (κ ^ 2 / 2 - af * κ) * J 2 K
            + (κ ^ 3 - af * κ ^ 2 / 2) * J 3 K + (-(af * κ ^ 3)) * J 4 K)
        + 8 * (1 / 100000) * (κ ^ 2 / 2)) :
    0 ≤ A1 + pf * I1 - I2 + ((κ - af) * (J 0 K + R * J 1 K)
      - κ ^ 2 * (1 - pf / 2) * (J 1 K + R * J 2 K - 1 * (1 - pf) * J 1 K)) := by
  have r1 : K * J 1 K = J 0 K - Real.exp (-K) := by
    have := J_succ K 0; norm_num at this; linarith
  have r2 : K * J 2 K = 2 * J 1 K - Real.exp (-K) := by
    have := J_succ K 1; norm_num at this; linarith
  have hphi := phi_ge pf K R hR0 hR1 hRK hKR1
  have hE0 : 0 ≤ Real.exp (-K) := (Real.exp_pos _).le
  have hE1 : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hd0 : 0 ≤ κ - af := by linarith
  have hd1 : κ - af ≤ af ^ 2 := by
    have h1 : pf * κ * af ≤ 1 * (2 * af) * af := by
      have := mul_le_mul hf3 hκ2a κ0 zero_le_one
      exact mul_le_mul_of_nonneg_right this hf0
    linarith only [h1, hκd]
  have heq : κ - af - pf * af ^ 2 / 2 = pf ^ 2 * af ^ 2 * κ / 4 := by
    linear_combination (1 + pf * af / 2) * hκd
  have he0 : 0 ≤ κ - af - pf * af ^ 2 / 2 := by rw [heq]; positivity
  have he1 : κ - af - pf * af ^ 2 / 2 ≤ af ^ 3 / 2 := by
    rw [heq]
    have h1 : pf ^ 2 ≤ 1 := by
      have := mul_le_mul hf3 hf3 hf2 zero_le_one; linarith only [this]
    have h2 : pf ^ 2 * (af ^ 2 * κ) ≤ 1 * (af ^ 2 * κ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : af ^ 2 * κ ≤ af ^ 2 * (2 * af) := mul_le_mul_of_nonneg_left hκ2a (by positivity)
    linarith only [h2, h3]
  have halg := alg_core af pf (κ - af) (κ - af - pf * af ^ 2 / 2) R K (Real.exp (-K))
    (J 0 K) (J 1 K) (J 2 K) (J 3 K) (J 4 K) hf0 (by linarith) hf2 hf3 hR0 hR1 hd0 hd1 he0 he1
    (by ring) hE0 hE1 (J_nonneg 0 K) (J_le_one 0 K hK0) (J_nonneg 1 K) (J_le_one 1 K hK0)
    (J_nonneg 2 K) (J_le_one 2 K hK0) (J_nonneg 3 K) (J_le_one 3 K hK0) (J_nonneg 4 K)
    (J_le_one 4 K hK0) κ (by ring) hPr0 hPr1 r1 r2 hphi
  have hpI1 := mul_le_mul_of_nonneg_left hI1 hf2
  have hpe : 0 ≤ (1 - pf) * (3 * (1 / 100000) * κ ^ 2) := mul_nonneg (by linarith) (by positivity)
  have hκsq : κ ^ 2 ≤ 4 * af ^ 2 := by
    have := pow_le_pow_left₀ κ0 hκ2a 2; linarith only [this]
  have haf3 : af ^ 3 ≤ 1 / 100000 * af ^ 2 := by
    have := mul_le_mul_of_nonneg_right hf1 (sq_nonneg af); linarith only [this]
  have haf2 := sq_nonneg af
  clear r1 r2 hphi heq
  linarith only [hA1, hpI1, hpe, hI2, halg, hκsq, haf3, haf2]

theorem small_case {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R c K Θ : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hΘ : Θ = c * R)
    (hbud : ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1)
    (hsmall : a f ≤ 1 / 100000) (hR1 : R ≤ 1) :
    0 ≤ -(Real.exp (-Kc) * (∏ g ∈ D.erase f, (1 - a g))) *
          (1 - a f - Real.exp (-(a f / (1 - p f * a f / 2))))
      + p f * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ D.erase f, (1 - v * a g)) *
          (a f / (1 - p f * a f / 2) * Real.exp (-(v * (a f / (1 - p f * a f / 2)))) - a f))
      - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((Kc - Rc) * (∏ g ∈ D.erase f, (1 - v * a g))
            + ∑ g ∈ D.erase f, p g * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
          (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
      + ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p f) * (a f / (1 - p f * a f / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by
  have hc1 : c = 1 := by rw [hc, if_pos hR1]
  rw [hc1] at hΘ hbud ⊢
  rw [one_mul] at hΘ
  rw [hΘ, sub_self, zero_mul, zero_mul, zero_mul, add_zero]
  have hA : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ (1 / 100000 : ℝ) ∧ 0 ≤ p g ∧ p g ≤ 1 :=
    fun g hg => ⟨(ha g hg).1, (hmax g hg).trans hsmall, (hp g hg).1, (hp g hg).2⟩
  have hAE : ∀ g ∈ D.erase f, 0 ≤ a g ∧ a g ≤ (1 / 100000 : ℝ) ∧ 0 ≤ p g ∧ p g ≤ 1 :=
    fun g hg => hA g (Finset.mem_of_mem_erase hg)
  have hε1 : (1 / 100000 : ℝ) ≤ 1 / 100 := by norm_num
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hA f hf
  obtain ⟨κ0, haκ, hκ2a, hκd, -⟩ := kap_basic (a f) (p f) (1 / 100000) hf0 hf1 hε1 hf2 hf3
  have hq : 0 < 1 - p f * a f / 2 := by nlinarith
  have hκdot : a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2
      = (a f / (1 - p f * a f / 2)) ^ 2 * (1 - p f / 2) := by
    field_simp; ring
  rw [hκdot]
  rw [← Finset.add_sum_erase D _ hf] at hK hR hbud
  have hκnn : ∀ g ∈ D.erase f, 0 ≤ a g / (1 - p g * a g / 2) := fun g hg => by
    obtain ⟨h1, h2, h3, h4⟩ := hAE g hg
    exact (kap_basic (a g) (p g) _ h1 h2 hε1 h3 h4).1
  have hSnn : 0 ≤ ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) := Finset.sum_nonneg hκnn
  have hSpnn : 0 ≤ ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) :=
    Finset.sum_nonneg (fun g hg => mul_nonneg (hAE g hg).2.2.1 (hκnn g hg))
  have hSRnn : 0 ≤ ∑ g ∈ D.erase f, (1 - p g) * (a g / (1 - p g * a g / 2)) :=
    Finset.sum_nonneg (fun g hg => mul_nonneg (by linarith [(hAE g hg).2.2.2]) (hκnn g hg))
  have hSsplit : ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2)
      = ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2))
        + ∑ g ∈ D.erase f, (1 - p g) * (a g / (1 - p g * a g / 2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun g _ => by ring)
  generalize hκdef : a f / (1 - p f * a f / 2) = κ at hK hR hbud κ0 haκ hκ2a hκd ⊢
  have hκd' : κ - a f ≤ κ ^ 2 / 2 := by
    have : p f * κ * a f ≤ κ * κ := by
      have h1 : p f * a f ≤ κ := by nlinarith
      nlinarith
    nlinarith
  have hκ1 : κ ≤ 1 := by linarith
  have hKc0 : 0 ≤ Kc := le_trans hRc hRcK
  have hKr0 : 0 ≤ ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) + Kc := by linarith
  have hKeq : K = κ + (∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) + Kc) := by rw [hK]; ring
  have hpκ : 0 ≤ (1 - p f) * κ := mul_nonneg (by linarith) κ0
  have hpκ' : 0 ≤ p f * κ := mul_nonneg hf2 κ0
  have hR0 : 0 ≤ R := by linarith
  have hKR : K - R = p f * κ + ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) := by
    rw [hK, hR, hSsplit]; ring
  have hS2 : ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) ≤ 2 := by linarith
  have hPr : ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) = K - R - p f * κ := by
    linarith
  have hPr0 : 0 ≤ ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) := by linarith
  have hPr1 : ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) ≤ 1 := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hI1 := I1_bound (D.erase f) a p (a f) κ K Kc hAE hS2 hKeq hKr0 hf0 haκ hκd' hκ1
  have hI2 := I2_bound (D.erase f) a p (a f) κ K Kc Rc hAE hS2 hKeq hKc0 (by linarith) hPr0 hPr1
    hf0 (by linarith) haκ hκd' hκ1
  have hA1 := A1_bound (D.erase f) a p (a f) κ K Kc hAE hS2 hKeq hKr0 hf0 (by linarith) haκ hκd' hκ1
  rw [hPr] at hI2
  obtain ⟨hC1, hC2, hC3⟩ := moments K R
  rw [hC1, hC2, hC3]
  exact assemble (a f) (p f) κ K R _ _ _ hf0 hf1 hf2 hf3 κ0 haκ hκ2a hκd hR0 hR1 hK0
    (by linarith) (by linarith) (by linarith) (by linarith) hA1 hI1 hI2

end OfflineStochMatch.Attenuation.SmallProof


namespace OfflineStochMatch.Attenuation.SmallProof

open OfflineStochMatch.Attenuation.PhiEps

/-- Second-order core for the overloaded case `1 ≤ R ≤ 3/2` (`c = 1/R`, `Θ = 1`). -/
lemma alg_core2 (a p d e R K E J0 J1 J2 J3 J4 c : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 1000)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR1 : 1 ≤ R) (hR2 : R ≤ 3 / 2) (hcR : c * R = 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ a ^ 2) (he0 : 0 ≤ e) (he1 : e ≤ a ^ 3 / 2) (hde : d = p * a ^ 2 / 2 + e)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (h0 : 0 ≤ J0) (h0' : J0 ≤ 1) (h1 : 0 ≤ J1) (h1' : J1 ≤ 1) (h2 : 0 ≤ J2) (h2' : J2 ≤ 1)
    (h3 : 0 ≤ J3) (h3' : J3 ≤ 1) (h4 : 0 ≤ J4) (h4' : J4 ≤ 1) (h10 : J1 ≤ J0) (h21 : J2 ≤ J1)
    (k : ℝ) (hkd : k = a + d)
    (hPr0 : 0 ≤ K - R - p * k) (hK2 : K ≤ 2)
    (r1 : K * J1 = J0 - E) (r2 : K * J2 = 2 * J1 - E)
    (hphi : 1 / 1000 ≤ p ^ 2 / 2 * J0 + (1 - 2 * p + 1 * p + p ^ 2 / 2) * J1
      + 1 * (p / 2 - 3 / 2) * J2) :
    a ^ 2 / 1000 - 41 * a ^ 3 ≤
      -E * ((1 + k + k ^ 2 / 2 + k ^ 3) * (1 - a) - 1)
      + p * (k * J0 - a * (J0 + k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3))
      - (K - R - p * k) * (k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3
          - a * (J1 + k * J2 + k ^ 2 * J3 / 2 + k ^ 3 * J4))
      + d * (J0 + 1 * J1) - k ^ 2 * (1 - p / 2) * (J1 + 1 * J2 - c * (1 - p) * J1)
      + (1 - c) * (1 - p) * k * J0 := by
  have hk0 : 0 ≤ k := by rw [hkd]; linarith
  have hak : a ≤ k := by rw [hkd]; linarith
  have hk2 : k ≤ 2 * a := by
    have : a ^ 2 ≤ a := by
      have := mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith) ha0
      nlinarith
    rw [hkd]; linarith
  have hbase := alg_core a p d e 1 K E J0 J1 J2 J3 J4 ha0 ha1 hp0 hp1 zero_le_one le_rfl hd0 hd1
    he0 he1 hde hE0 hE1 h0 h0' h1 h1' h2 h2' h3 h3' h4 h4' k hkd (by linarith) (by
      have := mul_nonneg hp0 hk0; linarith) r1 r2
    hphi
  set P2 := k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3 - a * (J1 + k * J2 + k ^ 2 * J3 / 2 + k ^ 3 * J4)
    with hP2
  have hid : -E * ((1 + k + k ^ 2 / 2 + k ^ 3) * (1 - a) - 1)
      + p * (k * J0 - a * (J0 + k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3))
      - (K - R - p * k) * P2
      + d * (J0 + 1 * J1) - k ^ 2 * (1 - p / 2) * (J1 + 1 * J2 - c * (1 - p) * J1)
      + (1 - c) * (1 - p) * k * J0
      = (-E * ((1 + k + k ^ 2 / 2 + k ^ 3) * (1 - a) - 1)
      + p * (k * J0 - a * (J0 + k * J1 + k ^ 2 * J2 / 2 + k ^ 3 * J3))
      - (K - 1 - p * k) * P2
      + d * (J0 + 1 * J1) - k ^ 2 * (1 - p / 2) * (p * J1 + 1 * J2))
      + ((R - 1) * P2 + (1 - c) * (1 - p) * (k * J0 - k ^ 2 * (1 - p / 2) * J1)) := by ring
  rw [hid]
  clear hid
  -- lower bound for P2
  have hk3 : k ^ 3 ≤ 8 * a ^ 3 := by
    have := pow_le_pow_left₀ hk0 hk2 3
    have e3 : (2 * a) ^ 3 = 8 * a ^ 3 := by ring
    linarith
  have hP2lb : -(a ^ 2 / 2) * (1 - p) * J1 - 8 * a ^ 4 ≤ P2 := by
    have eP : P2 - ((a ^ 2 / 2) * (J1 - J2) - (a ^ 2 / 2) * (1 - p) * J1 - 8 * a ^ 4)
        = e * J1 + d ^ 2 / 2 * J2 + k ^ 2 * (k - a / 2) * J3 + a * (8 * a ^ 3 - k ^ 3 * J4) := by
      rw [hP2, hkd, hde]; ring
    have t1 : 0 ≤ e * J1 := mul_nonneg he0 h1
    have t2 : 0 ≤ d ^ 2 / 2 * J2 := by positivity
    have t3 : 0 ≤ k ^ 2 * (k - a / 2) * J3 :=
      mul_nonneg (mul_nonneg (sq_nonneg k) (by linarith)) h3
    have t4 : 0 ≤ a * (8 * a ^ 3 - k ^ 3 * J4) := by
      apply mul_nonneg ha0
      have := mul_le_of_le_one_right (pow_nonneg hk0 3) h4'
      linarith
    have t5 : 0 ≤ (a ^ 2 / 2) * (J1 - J2) := mul_nonneg (by positivity) (by linarith)
    linarith only [eP, t1, t2, t3, t4, t5]
  -- the overload slack dominates
  have hc0 : 0 < c := by
    by_contra hc; push_neg at hc
    have : c * R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith
  have hc23 : 2 / 3 ≤ c := by
    have : c * R ≤ c * (3 / 2) := mul_le_mul_of_nonneg_left hR2 hc0.le
    linarith
  have hc1 : c ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hR1 hc0.le
    linarith
  have h1c : 1 - c = c * (R - 1) := by linear_combination -hcR
  have hρ : 0 ≤ R - 1 := by linarith
  have hr : 0 ≤ 1 - p := by linarith
  have hW : (a - 4 * a ^ 2) * J1 ≤ k * J0 - k ^ 2 * (1 - p / 2) * J1 := by
    have w1 : a * J1 ≤ k * J0 := mul_le_mul hak h10 h1 hk0
    have hkk : k ^ 2 ≤ 4 * a ^ 2 := by
      have := pow_le_pow_left₀ hk0 hk2 2
      have e2 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
      linarith
    have w2 : k ^ 2 * (1 - p / 2) * J1 ≤ 4 * a ^ 2 * J1 := by
      have : k ^ 2 * (1 - p / 2) ≤ 4 * a ^ 2 :=
        (mul_le_of_le_one_right (sq_nonneg k) (by linarith)).trans hkk
      exact mul_le_mul_of_nonneg_right this h1
    linarith
  have ha4 : 0 ≤ a - 4 * a ^ 2 := by
    have : a - 4 * a ^ 2 = a * (1 - 4 * a) := by ring
    rw [this]; exact mul_nonneg ha0 (by linarith)
  have hS1 : (1 - c) * (1 - p) * ((a - 4 * a ^ 2) * J1)
      ≤ (1 - c) * (1 - p) * (k * J0 - k ^ 2 * (1 - p / 2) * J1) :=
    mul_le_mul_of_nonneg_left hW (mul_nonneg (by linarith) hr)
  have hS2 : 0 ≤ (R - 1) * ((1 - p) * J1) * (c * (a - 4 * a ^ 2) - a ^ 2 / 2) := by
    apply mul_nonneg (mul_nonneg hρ (mul_nonneg hr h1))
    have q1 := mul_le_mul_of_nonneg_right hc23 ha4
    have q2 : 0 ≤ a * (2 / 3 - 19 / 6 * a) := mul_nonneg ha0 (by linarith)
    linarith only [q1, q2]
  have hS3 : (R - 1) * (-(a ^ 2 / 2) * (1 - p) * J1 - 8 * a ^ 4) ≤ (R - 1) * P2 :=
    mul_le_mul_of_nonneg_left hP2lb hρ
  have hS4 : (R - 1) * (8 * a ^ 4) ≤ a ^ 3 := by
    have : 8 * a ^ 4 ≤ 2 * a ^ 3 := by
      have := mul_le_mul_of_nonneg_left ha1 (pow_nonneg ha0 3)
      have e4 : a ^ 3 * a = a ^ 4 := by ring
      linarith
    have h8 : 0 ≤ 8 * a ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right (show R - 1 ≤ 1 / 2 by linarith) h8
    linarith
  have hS1' : (1 - c) * (1 - p) * ((a - 4 * a ^ 2) * J1)
      = c * (R - 1) * (1 - p) * ((a - 4 * a ^ 2) * J1) := by rw [h1c]
  linarith only [hbase, hS1, hS1', hS2, hS3, hS4]

/-- Scalar assembly of the small-edge estimate, overloaded case. -/
lemma assemble2 (af pf κ K R c A1 I1 I2 : ℝ) (hf0 : 0 ≤ af) (hf1 : af ≤ 1 / 100000) (hf2 : 0 ≤ pf)
    (hf3 : pf ≤ 1) (κ0 : 0 ≤ κ) (haκ : af ≤ κ) (hκ2a : κ ≤ 2 * af) (hκd : κ - af = pf * κ * af / 2)
    (hR1 : 1 ≤ R) (hR2 : R ≤ 3 / 2) (hcR : c * R = 1) (hK0 : 0 ≤ K) (hRK : R ≤ K) (hK2 : K ≤ 2)
    (hPr0 : 0 ≤ K - R - pf * κ)
    (hA1 : -Real.exp (-K) * ((1 + κ + κ ^ 2 / 2 + κ ^ 3) * (1 - af) - 1)
      - 3 * (1 / 100000) * (κ ^ 2 / 2) ≤ A1)
    (hI1 : (κ - af) * J 0 K + (-(af * κ)) * J 1 K + (-(af * κ ^ 2 / 2)) * J 2 K
      + (-(af * κ ^ 3)) * J 3 K + 0 * J 4 K - 3 * (1 / 100000) * κ ^ 2 ≤ I1)
    (hI2 : I2 ≤ (K - R - pf * κ) *
          (0 * J 0 K + (κ - af) * J 1 K + (κ ^ 2 / 2 - af * κ) * J 2 K
            + (κ ^ 3 - af * κ ^ 2 / 2) * J 3 K + (-(af * κ ^ 3)) * J 4 K)
        + 8 * (1 / 100000) * (κ ^ 2 / 2)) :
    0 ≤ A1 + pf * I1 - I2 + ((κ - af) * (J 0 K + 1 * J 1 K)
      - κ ^ 2 * (1 - pf / 2) * (J 1 K + 1 * J 2 K - c * (1 - pf) * J 1 K))
      + (1 - c) * (1 - pf) * κ * J 0 K := by
  have r1 : K * J 1 K = J 0 K - Real.exp (-K) := by
    have := J_succ K 0; norm_num at this; linarith
  have r2 : K * J 2 K = 2 * J 1 K - Real.exp (-K) := by
    have := J_succ K 1; norm_num at this; linarith
  have hphi := phi_ge pf K 1 zero_le_one le_rfl (by linarith) (by linarith)
  have hE0 : 0 ≤ Real.exp (-K) := (Real.exp_pos _).le
  have hE1 : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hd0 : 0 ≤ κ - af := by linarith
  have hd1 : κ - af ≤ af ^ 2 := by
    have h1 : pf * κ * af ≤ 1 * (2 * af) * af := by
      have := mul_le_mul hf3 hκ2a κ0 zero_le_one
      exact mul_le_mul_of_nonneg_right this hf0
    linarith only [h1, hκd]
  have heq : κ - af - pf * af ^ 2 / 2 = pf ^ 2 * af ^ 2 * κ / 4 := by
    linear_combination (1 + pf * af / 2) * hκd
  have he0 : 0 ≤ κ - af - pf * af ^ 2 / 2 := by rw [heq]; positivity
  have he1 : κ - af - pf * af ^ 2 / 2 ≤ af ^ 3 / 2 := by
    rw [heq]
    have h1 : pf ^ 2 ≤ 1 := by
      have := mul_le_mul hf3 hf3 hf2 zero_le_one; linarith only [this]
    have h2 : pf ^ 2 * (af ^ 2 * κ) ≤ 1 * (af ^ 2 * κ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : af ^ 2 * κ ≤ af ^ 2 * (2 * af) := mul_le_mul_of_nonneg_left hκ2a (by positivity)
    linarith only [h2, h3]
  have halg := alg_core2 af pf (κ - af) (κ - af - pf * af ^ 2 / 2) R K (Real.exp (-K))
    (J 0 K) (J 1 K) (J 2 K) (J 3 K) (J 4 K) c hf0 (by linarith) hf2 hf3 hR1 hR2 hcR hd0 hd1 he0 he1
    (by ring) hE0 hE1 (J_nonneg 0 K) (J_le_one 0 K hK0) (J_nonneg 1 K) (J_le_one 1 K hK0)
    (J_nonneg 2 K) (J_le_one 2 K hK0) (J_nonneg 3 K) (J_le_one 3 K hK0) (J_nonneg 4 K)
    (J_le_one 4 K hK0) (J_le_succ 0 K) (J_le_succ 1 K) κ (by ring) hPr0 hK2 r1 r2 hphi
  have hpI1 := mul_le_mul_of_nonneg_left hI1 hf2
  have hpe : 0 ≤ (1 - pf) * (3 * (1 / 100000) * κ ^ 2) := mul_nonneg (by linarith) (by positivity)
  have hκsq : κ ^ 2 ≤ 4 * af ^ 2 := by
    have := pow_le_pow_left₀ κ0 hκ2a 2; linarith only [this]
  have haf3 : af ^ 3 ≤ 1 / 100000 * af ^ 2 := by
    have := mul_le_mul_of_nonneg_right hf1 (sq_nonneg af); linarith only [this]
  have haf2 := sq_nonneg af
  clear r1 r2 hphi heq
  linarith only [hA1, hpI1, hpe, hI2, halg, hκsq, haf3, haf2]

theorem small_case2 {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R c K Θ : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hΘ : Θ = c * R)
    (hbud : ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1)
    (hsmall : a f ≤ 1 / 100000) (hR1 : 1 < R) (hRlow : R ≤ 3 / 2) :
    0 ≤ -(Real.exp (-Kc) * (∏ g ∈ D.erase f, (1 - a g))) *
          (1 - a f - Real.exp (-(a f / (1 - p f * a f / 2))))
      + p f * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ D.erase f, (1 - v * a g)) *
          (a f / (1 - p f * a f / 2) * Real.exp (-(v * (a f / (1 - p f * a f / 2)))) - a f))
      - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((Kc - Rc) * (∏ g ∈ D.erase f, (1 - v * a g))
            + ∑ g ∈ D.erase f, p g * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
          (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
      + ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p f) * (a f / (1 - p f * a f / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by
  have hc1 : c = 1 / R := by rw [hc, if_neg (not_le.2 hR1)]
  have hcR : c * R = 1 := by rw [hc1]; field_simp
  have hcR' : (1 - c) * R = R - 1 := by linear_combination (-1 : ℝ) * hcR
  rw [hcR'] at hbud
  rw [hcR] at hΘ
  rw [hΘ]
  have hA : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ (1 / 100000 : ℝ) ∧ 0 ≤ p g ∧ p g ≤ 1 :=
    fun g hg => ⟨(ha g hg).1, (hmax g hg).trans hsmall, (hp g hg).1, (hp g hg).2⟩
  have hAE : ∀ g ∈ D.erase f, 0 ≤ a g ∧ a g ≤ (1 / 100000 : ℝ) ∧ 0 ≤ p g ∧ p g ≤ 1 :=
    fun g hg => hA g (Finset.mem_of_mem_erase hg)
  have hε1 : (1 / 100000 : ℝ) ≤ 1 / 100 := by norm_num
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hA f hf
  obtain ⟨κ0, haκ, hκ2a, hκd, -⟩ := kap_basic (a f) (p f) (1 / 100000) hf0 hf1 hε1 hf2 hf3
  have hq : 0 < 1 - p f * a f / 2 := by nlinarith
  have hκdot : a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2
      = (a f / (1 - p f * a f / 2)) ^ 2 * (1 - p f / 2) := by
    field_simp; ring
  rw [hκdot]
  rw [← Finset.add_sum_erase D _ hf] at hK hR hbud
  have hκnn : ∀ g ∈ D.erase f, 0 ≤ a g / (1 - p g * a g / 2) := fun g hg => by
    obtain ⟨h1, h2, h3, h4⟩ := hAE g hg
    exact (kap_basic (a g) (p g) _ h1 h2 hε1 h3 h4).1
  have hSnn : 0 ≤ ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) := Finset.sum_nonneg hκnn
  have hSpnn : 0 ≤ ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) :=
    Finset.sum_nonneg (fun g hg => mul_nonneg (hAE g hg).2.2.1 (hκnn g hg))
  have hSRnn : 0 ≤ ∑ g ∈ D.erase f, (1 - p g) * (a g / (1 - p g * a g / 2)) :=
    Finset.sum_nonneg (fun g hg => mul_nonneg (by linarith [(hAE g hg).2.2.2]) (hκnn g hg))
  have hSsplit : ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2)
      = ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2))
        + ∑ g ∈ D.erase f, (1 - p g) * (a g / (1 - p g * a g / 2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun g _ => by ring)
  generalize hκdef : a f / (1 - p f * a f / 2) = κ at hK hR hbud κ0 haκ hκ2a hκd ⊢
  have hκd' : κ - a f ≤ κ ^ 2 / 2 := by
    have : p f * κ * a f ≤ κ * κ := by
      have h1 : p f * a f ≤ κ := by nlinarith
      nlinarith
    nlinarith
  have hκ1 : κ ≤ 1 := by linarith
  have hKc0 : 0 ≤ Kc := le_trans hRc hRcK
  have hKr0 : 0 ≤ ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) + Kc := by linarith
  have hKeq : K = κ + (∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) + Kc) := by rw [hK]; ring
  have hpκ : 0 ≤ (1 - p f) * κ := mul_nonneg (by linarith) κ0
  have hpκ' : 0 ≤ p f * κ := mul_nonneg hf2 κ0
  have hR0 : 0 ≤ R := by linarith
  have hR1' : 1 ≤ R := hR1.le
  have hKR : K - R = p f * κ + ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) := by
    rw [hK, hR, hSsplit]; ring
  have hS2 : ∑ g ∈ D.erase f, a g / (1 - p g * a g / 2) ≤ 2 := by linarith
  have hPr : ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) = K - R - p f * κ := by
    linarith
  have hPr0 : 0 ≤ ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) := by linarith
  have hPr1 : ∑ g ∈ D.erase f, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) ≤ 1 := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hI1 := I1_bound (D.erase f) a p (a f) κ K Kc hAE hS2 hKeq hKr0 hf0 haκ hκd' hκ1
  have hI2 := I2_bound (D.erase f) a p (a f) κ K Kc Rc hAE hS2 hKeq hKc0 (by linarith) hPr0 hPr1
    hf0 (by linarith) haκ hκd' hκ1
  have hA1 := A1_bound (D.erase f) a p (a f) κ K Kc hAE hS2 hKeq hKr0 hf0 (by linarith) haκ hκd' hκ1
  rw [hPr] at hI2
  obtain ⟨hC1, hC2, hC3⟩ := moments K 1
  have hC4 := (moments K 0).1
  have hC4' : ∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) = J 0 K := by
    rw [← show J 0 K + 0 * J 1 K = J 0 K by ring, ← hC4]
    congr 1; funext v; ring
  rw [hC1, hC2, hC3, hC4']
  exact assemble2 (a f) (p f) κ K R c _ _ _ hf0 hf1 hf2 hf3 κ0 haκ hκ2a hκd hR1' hRlow hcR hK0
    (by linarith) (by linarith) (by linarith) hA1 hI1 hI2

end OfflineStochMatch.Attenuation.SmallProof


open OfflineStochMatch.Attenuation in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R c K Θ : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hΘ : Θ = c * R)
    (hbud : ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2)
    (hlarge : 1 / 100000 < a f ∨ 1 < R) :
    0 ≤ -(Real.exp (-Kc) * (∏ g ∈ D.erase f, (1 - a g))) *
          (1 - a f - Real.exp (-(a f / (1 - p f * a f / 2))))
      + p f * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ D.erase f, (1 - v * a g)) *
          (a f / (1 - p f * a f / 2) * Real.exp (-(v * (a f / (1 - p f * a f / 2)))) - a f))
      - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((Kc - Rc) * (∏ g ∈ D.erase f, (1 - v * a g))
            + ∑ g ∈ D.erase f, p g * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
          (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
      + ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p f) * (a f / (1 - p f * a f / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by

  by_cases hs : a f ≤ 1 / 100000
  · have hR1 : 1 < R := by
      rcases hlarge with h | h
      · exact absurd hs (not_le.2 h)
      · exact h
    exact SmallProof.small_case2 D a p f hf hp ha hmax Kc Rc R c K Θ hRc hRcK hR hc hK hΘ hbud
      hs hR1 hRlow
  · exact side_lc_two_step_ibp_big D a p f hf hp ha hmax Kc Rc R c K Θ hRc hRcK hR hc hK hΘ hbud
      hRlow (not_le.1 hs)
