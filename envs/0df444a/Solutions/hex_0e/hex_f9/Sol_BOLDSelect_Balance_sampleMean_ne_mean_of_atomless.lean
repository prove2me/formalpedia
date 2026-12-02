-- Prove2me | solution 1 for BOLDSelect.Balance.sampleMean_ne_mean_of_atomless
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:37:26.38134+00:00
-- url     : https://prove2.me/submissions/050bbfb3-762b-42e0-a933-7084a61d6dec

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- If `X` is atomless and independent of `R`, then `X + R` hits a fixed value with probability 0. -/
lemma a1_add_eq_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R) (hind : IndepFun X R P)
    (hna : ∀ c, (P.map X) {c} = 0) (d : ℝ) : P {ω | X ω + R ω = d} = 0 := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hR.aemeasurable).1 hind
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = d} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have e1 : P {ω | X ω + R ω = d} = (P.map (fun ω => (X ω, R ω))) {p | p.1 + p.2 = d} := by
    rw [Measure.map_apply (hX.prodMk hR) hs]; rfl
  rw [e1, hmap, Measure.prod_apply_symm hs]
  have : ∀ y : ℝ, (P.map X) ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = d}) = 0 := by
    intro y
    have : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = d} = {d - y} := by
      ext x; simp [eq_sub_iff_add_eq]
    rw [this, hna]
  simp only [this, lintegral_zero]

/-- A sum of `k ≥ 1` observations of one alternative hits a fixed value with probability 0. -/
lemma a1_sum_null {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Fin M → Measure ℝ} {W : Fin M → ℕ → Ω → ℝ} (hW : ObsArray P F W)
    (hF : ∀ x c, F x {c} = 0) (y : Fin M) (k : ℕ) (hk : 1 ≤ k) (d : ℝ) :
    P {ω | ∑ j ∈ Finset.range k, W y j ω = d} = 0 := by
  set f : Fin M × ℕ → Ω → ℝ := fun p => W p.1 p.2 with hf
  have hfm : ∀ p, Measurable (f p) := fun p => hW.meas p.1 p.2
  set s : Finset (Fin M × ℕ) := (Finset.Ico 1 k).image (fun j => (y, j)) with hs
  have hns : (y, 0) ∉ s := by
    simp [hs]
  have hind : IndepFun (∑ p ∈ s, f p) (f (y, 0)) P :=
    hW.indep.indepFun_finsetSum_of_notMem hfm hns
  have hRm : Measurable (∑ p ∈ s, f p) := by
    have := Finset.measurable_sum s fun p _ => hfm p
    convert this using 1; funext ω; exact Finset.sum_apply _ _ _
  have hsplit : ∀ ω, ∑ j ∈ Finset.range k, W y j ω = W y 0 ω + (∑ p ∈ s, f p) ω := by
    intro ω
    rw [Finset.sum_apply, hs, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have : {ω | ∑ j ∈ Finset.range k, W y j ω = d} = {ω | W y 0 ω + (∑ p ∈ s, f p) ω = d} := by
    ext ω; simp only [Set.mem_setOf_eq, hsplit]
  rw [this]
  exact a1_add_eq_null (hW.meas y 0) hRm hind.symm (by rw [hW.law y 0]; exact hF y) d

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (hF : ∀ x c, F x {c} = 0) (μ : Fin M → ℝ) (θ0 : Fin M → ℝ)
    (hθ0 : ∀ x y, x ≠ y → θ0 y ≠ μ x) :
    ∀ᵐ ω ∂P, ∀ xs : ℕ → Fin M, ∀ n x y, x ≠ y →
      sampleMean θ0 (fun z k => W z k ω) xs n y ≠ μ x := by
  have hae : ∀ᵐ ω ∂P, ∀ x y : Fin M, ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range k, W y j ω ≠ (k : ℝ) * μ x := by
    rw [ae_all_iff]; intro x
    rw [ae_all_iff]; intro y
    rw [ae_all_iff]; intro k
    rw [ae_iff]
    by_cases hk : 1 ≤ k
    · refine measure_mono_null (fun ω hω => ?_) (a1_sum_null hW hF y k hk ((k : ℝ) * μ x))
      simp only [Set.mem_setOf_eq, _root_.not_imp, not_not] at hω
      exact hω.2
    · have : {ω | ¬(1 ≤ k → ∑ j ∈ Finset.range k, W y j ω ≠ (k : ℝ) * μ x)} = ∅ := by
        ext ω; simp [hk]
      rw [this, measure_empty]
  filter_upwards [hae] with ω hω
  intro xs n x y hxy
  unfold sampleMean
  split_ifs with h0
  · exact hθ0 x y hxy
  · intro heq
    have hk : 1 ≤ sampleCount xs n y := Nat.one_le_iff_ne_zero.2 h0
    have hkR : (sampleCount xs n y : ℝ) ≠ 0 := by exact_mod_cast h0
    rw [div_eq_iff hkR] at heq
    exact hω x y _ hk (by rw [heq]; ring)


