-- Prove2me | solution 3 for NullConeCut.finrank_le_of_cofinal_quarter_gap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:51:03.465128+00:00
-- url     : https://prove2.me/submissions/bcd3ea4d-ed51-4a91-b534-4d5d05eb6a5a

import Mathlib
import Theorems.hex_f3.hex_2b.Thm_NullConeCap_signed_cycles_of_spectral_boost

open Filter Finset MeasureTheory
open scoped ENNReal

private theorem finite_of_bounded_cycle_weights {ι : Type*} (w : ι → ℝ)
    {c M : ℝ} (hc : 0 < c) (floor : ∀ i, c ≤ w i)
    (bounded : ∀ P : Finset ι, ∑ i ∈ P, w i ≤ M) : Finite ι := by
  classical
  by_contra hn
  have : Infinite ι := not_finite_iff_infinite.mp hn
  let μ : Measure PUnit.{1} := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let E := Lp ℂ 2 μ
  let v : E := Lp.const 2 μ (1 : ℂ)
  have hnorm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [Lp.norm_const' (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℂ)) (by norm_num) (by norm_num)]
    simp
  have h := NullConeCap.signed_cycles_of_spectral_boost (H := E) (μ := μ) (Cycle := ι) (r := 1)
    (LinearIsometry.id : E →ₗᵢ[ℂ] E) (fun _ => 0) (by decide) (fun i _ => w i)
    (m := c) (δ := 2) hc (by norm_num) (fun i _ => floor i)
    0 0 0 0 (fun _ => v) (fun _ => v) (by exact fun _ _ => ⟨hnorm, hnorm⟩)
    (by intro P _; simp) (by intro P _; simp) (by intro P _; simp) (by norm_num)
  have diverges : Tendsto (fun P : Finset ι => -(∑ i ∈ P, w i)) atTop atBot := by
    convert h using 1
    funext P
    norm_num [Fin.sum_univ_one]
  obtain ⟨P, hP⟩ := (tendsto_atBot.1 diverges (-M - 1)).exists
  linarith only [hP, bounded P]


theorem solution {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ι → ℝ) (response Z : Finset ι → ℝ) {c δ B : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (floor : ∀ i, c ≤ w i)
    (cofinal : ∀ S : Finset ι, ∃ P : Finset ι, S ⊆ P ∧ |response P| ≤ δ / 4 ∧
      Z P = (∑ i ∈ P, w i) * (response P - δ / 2) ∧ |Z P| ≤ B) :
    FiniteDimensional ℂ H ∧ (Module.finrank ℂ H : ℝ) ≤ 4 * B / (c * δ) := by
  classical
  have hw (i : ι) : 0 ≤ w i := hc.le.trans (floor i)
  have traceBound (S : Finset ι) : ∑ i ∈ S, w i ≤ 4 * B / δ := by
    obtain ⟨P, inclusion, small, formula, bounded⟩ := cofinal S
    have nonnegative : 0 ≤ ∑ i ∈ P, w i := Finset.sum_nonneg (fun i _ => hw i)
    have upper := (le_abs_self _).trans small
    have weighted := mul_le_mul_of_nonneg_left upper nonnegative
    have negative := (abs_le.mp bounded).1
    rw [formula] at negative
    apply (Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun i _ _ => hw i)).trans
    rw [le_div_iff₀ hδ]
    nlinarith only [weighted, negative]
  have : Finite ι := finite_of_bounded_cycle_weights w hc floor traceBound
  let _ := Fintype.ofFinite ι
  have : FiniteDimensional ℂ H := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis]
  have h := (Finset.sum_le_sum (s := (univ : Finset ι)) (fun i _ => floor i)).trans (traceBound univ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (le_div_iff₀ (mul_pos hc hδ)).2
  have scaled := mul_le_mul_of_nonneg_right h hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at scaled
  simpa only [mul_assoc] using scaled
