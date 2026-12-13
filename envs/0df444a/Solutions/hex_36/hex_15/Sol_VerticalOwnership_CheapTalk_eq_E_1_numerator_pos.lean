-- Prove2me | solution 1 for VerticalOwnership.CheapTalk.eq_E_1_numerator_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T09:08:38.050732+00:00
-- url     : https://prove2.me/submissions/d5e9f026-63b5-4784-ba36-34eef010dda5

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting

open MeasureTheory ProbabilityTheory Filter Topology
open VerticalOwnership.CheapTalk

theorem solution (M : Model) (hM : M.Standing) :
    0 < M.πr M.μL 0 M.KH - M.πr M.μL 0 M.KL := by
  have := hM.prob
  have hw : 0 < M.w := by linarith [hM.c_pos, hM.c_lt_w]
  have hzs1 : M.zs < 1 := by
    unfold Model.zs
    have : 0 < M.c / M.w := div_pos hM.c_pos hw
    linarith
  set a := M.Finv M.zs with ha_def
  have hbdd : BddBelow {x : ℝ | M.zs ≤ cdf M.P x} := by
    refine ⟨M.εlo, fun x hx => ?_⟩
    by_contra h
    push_neg at h
    have h1 := (cdf M.P).mono h.le
    rw [hM.cdf_εlo] at h1
    have hzs0 : 0 < M.zs := by
      unfold Model.zs
      rw [sub_pos, div_lt_one hw]; exact hM.c_lt_w
    simp only [Set.mem_setOf_eq] at hx
    linarith
  have hlt : ∀ x < a, cdf M.P x < M.zs := by
    intro x hx
    by_contra h
    push_neg at h
    have := csInf_le hbdd (show x ∈ {x : ℝ | M.zs ≤ cdf M.P x} from h)
    rw [ha_def, Model.Finv] at hx
    linarith
  have hcont : Function.leftLim (cdf M.P) a = cdf M.P a := by
    have h0 : M.P {a} = 0 := hM.density (Real.volume_singleton)
    have h1 := (cdf M.P).measure_singleton a
    rw [measure_cdf, h0] at h1
    have h2 := (cdf M.P).mono.leftLim_le (le_refl a)
    have h3 : cdf M.P a - Function.leftLim (cdf M.P) a ≤ 0 := ENNReal.ofReal_eq_zero.mp h1.symm
    linarith
  have hFa : cdf M.P a ≤ M.zs := by
    rw [← hcont]
    refine le_of_tendsto ((cdf M.P).mono.tendsto_leftLim a) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hlt x hx).le
  have hPpos : 0 < M.P (Set.Ioi a) := by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf]
    rw [tsub_pos_iff_lt]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  have hint : ∀ K : ℝ, Integrable (fun ε : ℝ =>
      (M.r - M.w) * min (M.μL + ε) K - M.w * max (0 - M.μL - ε) 0) M.P := by
    intro K
    have hi : Integrable (fun ε : ℝ => ε) M.P := hM.integrable
    refine Integrable.sub (Integrable.const_mul ?_ _) (Integrable.const_mul ?_ _)
    · exact ((integrable_const M.μL).add hi).inf (integrable_const K)
    · exact (((integrable_const (0 : ℝ)).sub (integrable_const M.μL)).sub hi).sup (integrable_const 0)
  have hKL : M.KL = M.μL + a := rfl
  have hKH : M.KH = M.μH + a := rfl
  have hLH : M.KL < M.KH := by rw [hKL, hKH]; linarith [hM.μL_lt_μH]
  unfold Model.πr
  rw [← integral_sub (hint _) (hint _)]
  refine (integral_pos_iff_support_of_nonneg (fun ε => ?_) ((hint _).sub (hint _))).mpr ?_
  · have h1 := min_le_min_left (M.μL + ε) hLH.le
    have h2 := hM.w_lt_r
    show (0:ℝ) ≤ ((M.r - M.w) * min (M.μL + ε) M.KH - M.w * max (0 - M.μL - ε) 0) -
      ((M.r - M.w) * min (M.μL + ε) M.KL - M.w * max (0 - M.μL - ε) 0)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h2.le)]
  · refine lt_of_lt_of_le hPpos (measure_mono fun ε hε => ?_)
    simp only [Set.mem_Ioi] at hε
    have e1 : min (M.μL + ε) M.KL = M.KL := min_eq_right (by rw [hKL]; linarith)
    have e2 : M.KL < min (M.μL + ε) M.KH := lt_min (by rw [hKL]; linarith) hLH
    have := hM.w_lt_r
    simp only [Function.mem_support]
    show ((M.r - M.w) * min (M.μL + ε) M.KH - M.w * max (0 - M.μL - ε) 0) -
      ((M.r - M.w) * min (M.μL + ε) M.KL - M.w * max (0 - M.μL - ε) 0) ≠ 0
    rw [e1]
    have : 0 < (M.r - M.w) * (min (M.μL + ε) M.KH - M.KL) := mul_pos (by linarith) (by linarith)
    intro h
    linarith


