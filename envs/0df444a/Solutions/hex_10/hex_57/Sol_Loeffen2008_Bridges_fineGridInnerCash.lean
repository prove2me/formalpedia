-- Prove2me | solution 1 for Loeffen2008.Bridges.fineGridInnerCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:57:07.205898+00:00
-- url     : https://prove2.me/submissions/696f1707-7fc5-4d14-82a2-31b98c34e567

import Mathlib
open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (u : ℕ → ℝ) (n : ℕ)
    (hu : u 0 = 0) (h : ℝ) (hmesh : ∀ i < n, u (i+1) ≤ u i+h)
    (τ : ℝ≥0∞) (W : ℝ → ℝ≥0∞) (hW : Antitone W) :
    (∫⁻ s in {s | 0 < s ∧ s ≤ u n ∧ ENNReal.ofReal (s+h) < τ}, W (s+h) ∂μ) ≤
      ∑ i ∈ Finset.range n, if ENNReal.ofReal (u (i+1)) < τ then
        W (u (i+1))*μ (Ioc (u i) (u (i+1))) else 0 := by
  let E : Set ℝ := {s | 0 < s ∧ s ≤ u n ∧ ENNReal.ofReal (s+h) < τ}
  let K : ℕ → ℝ → ℝ≥0∞ := fun i =>
    if ENNReal.ofReal (u (i+1)) < τ then (Ioc (u i) (u (i+1))).indicator
       (fun _ => W (u (i+1))) else fun _ => 0
  have hE : MeasurableSet E := by
    have hm : MeasurableSet {s : ℝ | ENNReal.ofReal (s+h) < τ} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.add_const h)) measurable_const
    have H : E = Ioc 0 (u n) ∩ {s : ℝ | ENNReal.ofReal (s+h) < τ} := by
      ext s
      simp only [E,mem_setOf_eq,mem_inter_iff,mem_Ioc,and_assoc]
    rw [H]
    exact measurableSet_Ioc.inter hm
  have hc : ∀ m (s : ℝ), 0 < s → s ≤ u m → ∃ i < m, s ∈ Ioc (u i) (u (i+1)) := by
    intro m
    induction m with
    | zero =>
        intro s hs hs'
        rw [hu] at hs'
        exact (not_lt_of_ge hs' hs).elim
    | succ m ih =>
        intro s hs hs'
        by_cases H : s ≤ u m
        · obtain ⟨i,hi,his⟩ := ih s hs H
          exact ⟨i,hi.trans (Nat.lt_succ_self _),his⟩
        · exact ⟨m,Nat.lt_succ_self _,lt_of_not_ge H,hs'⟩
  have hm (i : ℕ) : Measurable (K i) := by
    unfold K
    split
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  have HP (s : ℝ) : E.indicator (fun t => W (t+h)) s ≤ ∑ i ∈ Finset.range n, K i s := by
    by_cases H : s ∈ E
    · obtain ⟨i,hi,his⟩ := hc n s H.1 H.2.1
      have HB : u (i+1) ≤ s+h := (hmesh i hi).trans (add_le_add his.1.le le_rfl)
      have HK := (ENNReal.ofReal_le_ofReal HB).trans_lt H.2.2
      rw [indicator_of_mem H]
      refine (hW HB).trans ?_
      apply le_trans ?_ (Finset.single_le_sum (f := fun i => K i s) (fun _ _ => zero_le) (Finset.mem_range.mpr hi))
      simp [K,HK,his]
    · simp [indicator_of_notMem H]
  have hi (i : ℕ) : (∫⁻ s, K i s ∂μ) =
      if ENNReal.ofReal (u (i+1)) < τ then W (u (i+1))*μ (Ioc (u i) (u (i+1))) else 0 := by
    unfold K
    split
    · rw [lintegral_indicator measurableSet_Ioc,lintegral_const,Measure.restrict_apply_univ]
    · simp
  change (∫⁻ s in E, W (s+h) ∂μ) ≤ _
  rw [← lintegral_indicator hE]
  apply (lintegral_mono HP).trans
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  simp_rw [hi]
  exact le_rfl
