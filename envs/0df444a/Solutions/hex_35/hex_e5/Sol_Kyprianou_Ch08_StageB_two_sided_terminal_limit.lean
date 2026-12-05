-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.two_sided_terminal_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:45.185351+00:00
-- url     : https://prove2.me/submissions/c09c1fbc-7541-4d8f-8ed8-391a3489c519

import Theorems.hex_e9.hex_fb.Thm_Kyprianou_Ch08_StageB_nonnegative_exit_payoff_from_truncated_means
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → ℝ≥0∞) (ht : Measurable τ) (hfin : ∀ᵐ w ∂P, τ w ≠ ⊤)
    (V : ℝ≥0 → Ω → ℝ) (hV : ∀ s, Measurable (V s)) (hVn : ∀ s w, 0 ≤ V s w)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ n : ℕ, ∀ w, (n : ℝ≥0∞) < τ w → V n w ≤ C)
    (hTermM : AEStronglyMeasurable (fun w => if τ w = ⊤ then 0 else V (τ w).toNNReal w) P)
    (hStopI : ∀ n : ℕ, Integrable (fun w => V ((min (τ w) (n : ℝ≥0∞)).toNNReal) w) P)
    (L : ℝ)
    (hL : Tendsto (fun n : ℕ => ∫ w, V ((min (τ w) (n : ℝ≥0∞)).toNNReal) w ∂P)
      atTop (𝓝 L)) :
    let f := fun w => if τ w = ⊤ then 0 else V (τ w).toNNReal w
    Integrable f P ∧ (∫ w, f w ∂P) = L := by
  classical
  intro f
  let A := fun n : ℕ => {w | τ w ≤ (n : ℝ≥0∞)}
  let R := fun n : ℕ => ((A n)ᶜ).indicator (V n)
  let U := fun (n : ℕ) w => V ((min (τ w) (n : ℝ≥0∞)).toNNReal) w
  have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_le ht measurable_const
  have hA : Monotone A := by
    intro n m hnm w hw
    change τ w ≤ (m : ℝ≥0∞)
    change τ w ≤ (n : ℝ≥0∞) at hw
    exact hw.trans (by exact_mod_cast hnm)
  have hcover : ∀ᵐ w ∂P, ∃ n, w ∈ A n := by
    filter_upwards [hfin] with w hw
    obtain ⟨n, hn⟩ := exists_nat_ge (τ w).toNNReal
    refine ⟨n,?_⟩
    change τ w ≤ (n : ℝ≥0∞)
    rw [← ENNReal.coe_toNNReal hw]
    exact_mod_cast hn
  have hRm (n : ℕ) : Measurable (R n) := (hV n).indicator (hAm n).compl
  have hRn (n : ℕ) (w : Ω) : 0 ≤ R n w ∧ R n w ≤ C := by
    by_cases hw : w ∈ A n
    · simp [R, hw, hC]
    · have h : (n : ℝ≥0∞) < τ w := lt_of_not_ge hw
      simp [R, hw, hVn _ _, hB n w h]
  have hRi (n : ℕ) : Integrable (R n) P := Integrable.of_bound (hRm n).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hRn n w).1]
      exact (hRn n w).2)
  have hRlimit : Tendsto (fun n => ∫ w, R n w ∂P) atTop (𝓝 0) := by
    have hp : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (𝓝 0) := by
      filter_upwards [hcover] with w hw
      obtain ⟨n,hn⟩ := hw
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      simp [R, hA hm hn]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => C) (fun n => (hRm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hRn n w).1]
        exact (hRn n w).2) hp
  have hfNon : 0 ≤ f := fun w => by simp only [f]; split <;> simp [hVn]
  have hsplit (n : ℕ) : (A n).indicator f = U n - R n := by
    funext w
    by_cases hw : w ∈ A n
    · have h : τ w ≤ (n : ℝ≥0∞) := hw
      have hh : τ w ≠ ⊤ := (h.trans_lt (ENNReal.natCast_lt_top n)).ne
      simp [f,R,U,hw,hh,min_eq_left h]
    · have h : (n : ℝ≥0∞) ≤ τ w := le_of_not_ge hw
      simp [R,U,hw,min_eq_right h]
  have hI (n : ℕ) : Integrable ((A n).indicator f) P :=
    (hsplit n).symm ▸ (hStopI n).sub (hRi n)
  have hTerm : Tendsto (fun n => ∫ w, (A n).indicator f w ∂P) atTop (𝓝 L) := by
    have hh := hL.sub hRlimit
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [] with n
    rw [hsplit]
    change (∫ w, U n w ∂P) - (∫ w, R n w ∂P) = ∫ w, U n w - R n w ∂P
    exact (integral_sub (show Integrable (U n) P from hStopI n) (hRi n)).symm
  have hnon : 0 ≤ L := ge_of_tendsto hTerm (Filter.Eventually.of_forall fun n =>
    integral_nonneg fun w => by
      by_cases hw : w ∈ A n
      · rw [Set.indicator_of_mem hw]; exact hfNon w
      · rw [Set.indicator_of_notMem hw]
        exact le_rfl)
  exact nonnegative_exit_payoff_from_truncated_means P f hTermM hfNon A hA hcover hI L hnon hTerm
