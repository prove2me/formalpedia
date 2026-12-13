-- Prove2me | solution 1 for RefractedLevy2010.Bridges.feedbackLimitHardRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:20:21.819459+00:00
-- url     : https://prove2.me/submissions/c769ba61-ffa7-4730-bf9b-0c6dcd043aa9

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem solution (F U : ℝ → ℝ) (δ b : ℝ)
    (V r : ℕ → ℝ → ℝ) (hVm : ∀ n, Measurable (V n)) (hrm : ∀ n, Measurable (r n))
    (hrx : ∀ n, Monotone (r n)) (hR : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (heq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s))
    (hU : ∀ t ≥ 0, Tendsto (fun n => V n t) atTop (𝓝 (U t)))
    (hn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t ≠ b) :
    ∀ t ≥ 0, U t = F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0 := by
  intro t ht
  classical
  have hdct : Tendsto (fun n => ∫ s in (0 : ℝ)..t, r n (V n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun n => ((hrm n).comp (hVm n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hR n (V n s)).1] using (hR n (V n s)).2
    · exact intervalIntegrable_const
    · rw [uIoc_of_le ht]
      have hne := (ae_restrict_iff' measurableSet_Ioi).mp hn
      filter_upwards [hne] with s hs hs'
      have hnec := hs hs'.1
      rcases lt_or_gt_of_ne hnec with h | h
      · let z := (U s + b)/2
        have hz1 : U s < z := by dsimp [z]; linarith
        have hz2 : z < b := by dsimp [z]; linarith
        have htend := (tendsto_order.mp (hU s hs'.1.le)).2 z hz1
        have hRz := hrlim z
        rw [if_neg hz2.not_gt] at hRz
        rw [if_neg h.not_gt]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRz
          (Eventually.of_forall fun n => (hR n _).1) (htend.mono fun n hn => hrx n hn.le)
      · let z := (U s + b)/2
        have hz1 : z < U s := by dsimp [z]; linarith
        have hz2 : b < z := by dsimp [z]; linarith
        have htend := (tendsto_order.mp (hU s hs'.1.le)).1 z hz1
        have hRz := hrlim z
        rw [if_pos hz2] at hRz
        rw [if_pos h]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hRz tendsto_const_nhds
          (htend.mono fun n hn => hrx n hn.le) (Eventually.of_forall fun n => (hR n _).2)
  exact tendsto_nhds_unique (hU t ht)
    ((hdct.const_mul δ).const_sub (F t) |>.congr fun n => (heq n t ht).symm)
