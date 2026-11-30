-- Prove2me | solution 1 for NullConeCap.signed_cycle_limit_of_independent_cap_recovery
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:12:38.75716+00:00
-- url     : https://prove2.me/submissions/f4ffeb49-5412-43b9-b772-08cffb5ed77f

import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Theorems.hex_1c.hex_cc.Thm_NullConeCap_mixed_overlap_identity_of_regulator_limit
import Theorems.hex_5f.hex_80.Thm_NullConeCap_uncut_cap_mass_recovery_of_uniform_tails
import Theorems.hex_69.hex_e7.Thm_NullConeGravity_signed_cycle_limit_of_matched_reflected_cap

open Filter
open scoped InnerProductSpace Topology BigOperators

private theorem cap_deficit_eq_residual_sq
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (column : ι → H) (ψ : H)
    (orthogonal : ∀ i j, i ≠ j → ⟪column i, column j⟫_ℂ = 0)
    (matched : ∀ i, ⟪column i, ψ⟫_ℂ = ⟪column i, column i⟫_ℂ)
    (S : Finset ι) :
    ‖ψ - ∑ i ∈ S, column i‖ ^ 2 = ‖ψ‖ ^ 2 - ∑ i ∈ S, ‖column i‖ ^ 2 := by
  classical
  let v := ∑ i ∈ S, column i
  have own (i : ι) (hi : i ∈ S) :
      ⟪column i, v⟫_ℂ = ⟪column i, column i⟫_ℂ := by
    dsimp [v]
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem i hi (fun j _ hj => orthogonal i j (Ne.symm hj))
  have norm_v : ‖v‖ ^ 2 = ∑ i ∈ S, ‖column i‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (⟪∑ i ∈ S, column i, v⟫_ℂ).re = _
    rw [sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [own i hi]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (column i)
  have cross : ⟪v, ψ - v⟫_ℂ = 0 := by
    change ⟪∑ i ∈ S, column i, ψ - v⟫_ℂ = 0
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i hi => by
      rw [inner_sub_right, matched i, own i hi, sub_self]
  have pythagoras : ‖ψ‖ ^ 2 = ‖v‖ ^ 2 + ‖ψ - v‖ ^ 2 := by
    have hsum : v + (ψ - v) = ψ := by abel
    simpa only [hsum, pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) v (ψ - v) cross
  change ‖ψ - v‖ ^ 2 = _
  linarith only [pythagoras, norm_v]

theorem solution
    {R ι Cycle H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] {F : Filter R} [F.NeBot]
    (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (support : R → Finset ι)
    (direct : R → H) (regulated : R → ι → H) (ψ : H) (column : ι → H)
    (X : H →L[ℂ] H)
    (orthogonal : ∀ i j, i ≠ j → ⟪column i, column j⟫_ℂ = 0)
    (direct_limit : Tendsto direct F (𝓝 ψ))
    (column_limit : ∀ i, Tendsto (fun r => regulated r i) F (𝓝 (column i)))
    (zero_outside : ∀ r i, i ∉ support r → regulated r i = 0)
    (mixed_defect : ∀ i, Tendsto (fun r =>
      ⟪regulated r i, direct r⟫_ℂ - ⟪regulated r i, regulated r i⟫_ℂ) F (𝓝 0))
    (mass_defect : Tendsto (fun r =>
      ‖direct r‖ ^ 2 - ∑ i ∈ support r, ‖regulated r i‖ ^ 2) F (𝓝 0))
    (uniform_tail : ∀ ε : ℝ, 0 < ε → ∃ P : Finset Cycle,
      ∀ᶠ r in F, ∑ i ∈ (support r \ cut P), ‖regulated r i‖ ^ 2 ≤ ε) :
    let cap := fun P => ∑ i ∈ cut P, column i
    Tendsto cap atTop (𝓝 ψ) ∧
      Tendsto (fun P => (⟪cap P, X (cap P)⟫_ℂ).re) atTop (𝓝 ((⟪ψ, X ψ⟫_ℂ).re)) := by
  classical
  have matched := NullConeCap.mixed_overlap_identity_of_regulator_limit
    direct regulated ψ column direct_limit column_limit mixed_defect
  have cut_mono : Monotone cut := by
    intro P Q hPQ i hi
    exact (members Q i).2 (hPQ ((members P i).1 hi))
  have recovered_mass := NullConeCap.uncut_cap_mass_recovery_of_uniform_tails
    cut support direct regulated ψ column cut_mono direct_limit column_limit zero_outside
    mass_defect uniform_tail
  have span_at_cap : ψ ∈ closure (↑(Submodule.span ℂ (Set.range column)) : Set H) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have half_positive : 0 < ε ^ 2 / 2 := by positivity
    have eventual :
        ∀ᶠ P in (atTop : Filter (Finset Cycle)),
          (∑ i ∈ cut P, ‖column i‖ ^ 2) ∈ Metric.ball (‖ψ‖ ^ 2) (ε ^ 2 / 2) :=
      recovered_mass.eventually (Metric.ball_mem_nhds _ half_positive)
    obtain ⟨P, hP⟩ := eventual.exists
    let v := ∑ i ∈ cut P, column i
    refine ⟨v, Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    have close_mass : |(∑ i ∈ cut P, ‖column i‖ ^ 2) - ‖ψ‖ ^ 2| < ε ^ 2 / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hP
    have residual := cap_deficit_eq_residual_sq column ψ orthogonal matched (cut P)
    change ‖ψ - v‖ ^ 2 = ‖ψ‖ ^ 2 - ∑ i ∈ cut P, ‖column i‖ ^ 2 at residual
    have close_vector : ‖ψ - v‖ ^ 2 < ε ^ 2 := by
      linarith only [residual, (abs_lt.mp close_mass).1, half_positive]
    rw [dist_eq_norm]
    exact lt_of_not_ge fun h =>
      (not_le_of_gt close_vector) ((sq_le_sq₀ hε.le (norm_nonneg _)).2 h)
  exact (NullConeGravity.signed_cycle_limit_of_matched_reflected_cap
    owner cut members column ψ X orthogonal matched span_at_cap).2
