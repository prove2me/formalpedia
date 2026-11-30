-- Prove2me | solution 1 for AvramDividend.Classical.levy_compact_lower_tail_exceptional_sets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:37:02.476308+00:00
-- url     : https://prove2.me/submissions/7f28fe5f-d014-4952-9a7e-8a32766943df

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_92.hex_06.Thm_AvramDividend_Classical_chat05_cantor_rational_schedule_dense
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (T : ℝ≥0) :
    ∃ E : ℕ → Set Ω, (∀ n, MeasurableSet (E n)) ∧
      Antitone E ∧ Tendsto (fun n => P (E n)) atTop (𝓝 0) ∧
      (∀ n ω, ω ∉ E n → ∀ t : ℝ≥0, t ≤ T → -(n : ℝ) ≤ X.X t ω) := by
  classical
  let sample : ℕ → ℝ≥0 := fun j =>
    ((Nat.unpair j).2 : ℝ≥0) *
      (((((Nat.unpair j).1 + 1) : ℕ) : ℝ≥0)⁻¹)
  have hdense : Dense (Set.range sample) := by
    simpa only [sample] using chat05_cantor_rational_schedule_dense
  let S : Set ℝ≥0 := {u | u ≤ T ∧ (u = T ∨ u ∈ Set.range sample)}
  have hCount : S.Countable := ((Set.countable_range sample).insert T).mono (by
    intro u hu
    exact hu.2)
  letI : Countable S := hCount.to_subtype
  let E : ℕ → Set Ω := fun n => ⋃ u : S, {ω | X.X u.1 ω < -(n : ℝ)}
  have hMeas (n : ℕ) : MeasurableSet (E n) := by
    apply MeasurableSet.iUnion
    intro u
    exact measurableSet_lt ((X.adapted u.1).mono (F.le u.1) le_rfl) measurable_const
  have hAnti : Antitone E := by
    intro i j hij ω hω
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hω
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact Set.mem_iUnion.mpr ⟨u, lt_of_lt_of_le hu (neg_le_neg hcast)⟩
  have hEmpty : (⋂ n, E n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    obtain ⟨b, hb⟩ := levy_path_bddBelow_finite_horizon X T ω
    obtain ⟨n, hn⟩ := exists_nat_gt (-b)
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hω n)
    have hl : b ≤ X.X u.1 ω := hb ⟨u.1, u.2.1, rfl⟩
    change X.X u.1 ω < -(n : ℝ) at hu
    linarith
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hMeas n).nullMeasurableSet) hAnti
    ⟨0, (measure_lt_top P (E 0)).ne⟩
  rw [hEmpty, measure_empty] at hlim
  refine ⟨E, hMeas, hAnti, hlim, ?_⟩
  intro n ω hω t ht
  have hSample (u : S) : -(n : ℝ) ≤ X.X u.1 ω := by
    apply le_of_not_gt
    intro hu
    exact hω (Set.mem_iUnion.mpr ⟨u, hu⟩)
  by_cases he : t = T
  · exact hSample ⟨t, ht, Or.inl he⟩
  · have ht' : t < T := lt_of_le_of_ne ht he
    by_contra! hbad
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.continuousWithinAt_iff.mp (X.rightCont ω t)
        (-(n : ℝ) - X.X t ω) (sub_pos.mpr hbad)
    have hp : 0 < δ.toNNReal := Real.toNNReal_pos.mpr hδ
    obtain ⟨u, huS, hu⟩ :=
      hdense.exists_between (lt_min ht' (lt_add_of_pos_right t hp))
    have huT : u ≤ T := hu.2.le.trans (min_le_left _ _)
    have hud : u < t + δ.toNNReal := hu.2.trans_le (min_le_right _ _)
    have hud' : (u : ℝ) < (t : ℝ) + δ := by
      simpa only [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] using
        (show (u : ℝ) < ((t + δ.toNNReal : ℝ≥0) : ℝ) by exact_mod_cast hud)
    have hdist : dist u t < δ := by
      change dist (u : ℝ) (t : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu.1.le))]
      linarith
    have hh := hclose (show u ∈ Ici t from hu.1.le) hdist
    rw [Real.dist_eq] at hh
    have hgood := hSample ⟨u, huT, Or.inr huS⟩
    have hupper := (abs_lt.mp hh).2
    linarith
