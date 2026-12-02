-- Prove2me | solution 1 for UnknownLoads.Refined.proposition_7_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:10:32.467158+00:00
-- url     : https://prove2.me/submissions/3296439e-2b45-4fbb-acaa-458bb8da14a6

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_b1.hex_aa.Thm_UnknownLoads_Refined_simple_events
import Theorems.hex_36.hex_f1.Thm_UnknownLoads_Refined_lemma_5_alpha
import Theorems.hex_e2.hex_3f.Thm_UnknownLoads_Refined_lemma_6
import Theorems.hex_5e.hex_6d.Thm_UnknownLoads_Refined_proposition_4

open MeasureTheory ProbabilityTheory Set Filter Topology
open UnknownLoads.Refined

theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℕ → ℝ} (sys : System D Ω P α) (hα : ∀ᶠ n : ℕ in atTop, α n < 1 - 1 / (n : ℝ)) :
    ∃ BT : ℕ, 0 < BT ∧ ∀ᵐ ω ∂P, sys.IsNicePath BT ω := by
  obtain ⟨BT, hBT, h5⟩ := lemma_5_alpha D sys hα
  refine ⟨BT, hBT, ?_⟩
  have hcr0 : ∀ t ∈ Icc 0 D.T, 0 ≤ D.cumRate t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 (fun s hs => D.lam_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
  have hint : IntervalIntegrable D.lam volume 0 D.T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le D.T_pos.le).2 ?_
    refine Measure.integrableOn_of_bounded (M := max D.C 0) measure_Icc_lt_top.ne
      D.lam_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [D.lam_nonneg s hs, le_max_right D.C 0],
      (D.lam_le s hs).trans (le_max_left _ _)⟩
  have hcrT : ∀ t ∈ Icc 0 D.T, D.cumRate t ≤ D.cumRate D.T := by
    intro t ht
    unfold LoadData.cumRate
    have h1 : IntervalIntegrable D.lam volume 0 t :=
      hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le D.T_pos.le]; exact Icc_subset_Icc le_rfl ht.2)
    have h2 : IntervalIntegrable D.lam volume t D.T :=
      hint.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le D.T_pos.le]; exact Icc_subset_Icc ht.1 le_rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have : 0 ≤ ∫ s in t..D.T, D.lam s :=
      intervalIntegral.integral_nonneg ht.2 (fun s hs => D.lam_nonneg s ⟨ht.1.trans hs.1, hs.2⟩)
    linarith
  have h6b := lemma_6 (sys.N 0) (D.cumRate D.T)
  have h6c : ∀ᵐ ω ∂P, ∀ i : ℕ, ∀ γ ∈ Ico (0 : ℝ) (1 / 2), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T),
        (n : ℝ) ^ γ * |((sys.N i).count ((n : ℝ) * t) ω : ℝ) / n - t| ≤ ε :=
    ae_all_iff.2 fun i => lemma_6 (sys.N i) (D.mu * i * D.T)
  filter_upwards [sys.init_space, sys.init_integral, sys.init_mult, sys.init_bound, sys.init_lim,
    sys.solves, simple_events D sys, proposition_4 D sys, h5, h6b, h6c]
    with ω hsp hint' hmul hbd hlim hsol hsimp h4 h5ω h6bω h6cω
  refine ⟨fun n hn => ⟨hsp n hn, hint' n hn, hmul n hn, (hbd n hn).1, (hbd n hn).2⟩,
    fun n hn => ⟨hsol n hn, hsimp n hn⟩, h4.1, h4.2.1, h4.2.2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨nT, hnT⟩ := eventually_atTop.1 h5ω
    exact ⟨nT, hnT⟩
  · intro i
    refine (hlim i).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 := (hsol n hn).2.2.2.1 0 ⟨le_rfl, D.T_pos.le⟩ i
    have ha : sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) 0 i = 0 := by
      unfold Primitives.arrivalProc
      split_ifs
      · rfl
      · simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
    have hd : sys.departureProc n ω (sys.q n ω) 0 i = 0 := by
      unfold Primitives.departureProc
      split_ifs
      · rfl
      · simp [(sys.N i).zero]
    rw [h0, ha, hd]; ring
  · intro γ hγ ε hε
    filter_upwards [h6bω γ hγ ε hε] with n hn t ht
    have := hn (D.cumRate t) ⟨hcr0 t ht, hcrT t ht⟩
    simpa [Primitives.arrivals, div_eq_inv_mul] using this
  · intro γ hγ i _ ε hε
    filter_upwards [h6cω i γ hγ ε hε] with n hn t ht
    simpa [div_eq_inv_mul] using hn t ht
