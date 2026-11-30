-- Prove2me | solution 1 for NullConeCut.finrank_le_of_cofinal_quarter_gap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:23:27.267926+00:00
-- url     : https://prove2.me/submissions/23eb14bb-0efa-479f-9c98-e56f0e52baa5

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic
import Theorems.hex_05.hex_44.Thm_NullConeCut_weight_floor_card_bound

theorem solution {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ι → ℝ) (response Z : Finset ι → ℝ) {c δ B : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (floor : ∀ i, c ≤ w i)
    (cofinal : ∀ S : Finset ι, ∃ P : Finset ι, S ⊆ P ∧ |response P| ≤ δ / 4 ∧
      Z P = (∑ i ∈ P, w i) * (response P - δ / 2) ∧ |Z P| ≤ B) :
    FiniteDimensional ℂ H ∧ (Module.finrank ℂ H : ℝ) ≤ 4 * B / (c * δ) := by
  classical
  have bound (S : Finset ι) : (S.card : ℝ) ≤ 4 * B / (c * δ) := by
    obtain ⟨P, inclusion, small, formula, bounded⟩ := cofinal S
    have mass := (NullConeCut.weight_floor_card_bound P w hc (fun i _ => floor i) le_rfl).1
    have nonneg : 0 ≤ ∑ i ∈ P, w i := Finset.sum_nonneg (fun i _ => (floor i).trans' hc.le)
    have upper := (le_abs_self _).trans small
    have negative := (abs_le.mp bounded).1
    rw [formula] at negative
    have weighted := mul_le_mul_of_nonneg_left upper nonneg
    have scaled := mul_le_mul_of_nonneg_right mass hδ.le
    have count : (S.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_le_card inclusion
    apply count.trans
    rw [le_div_iff₀ (mul_pos hc hδ)]
    nlinarith
  haveI : Finite ι := by
    by_contra hinf
    haveI : Infinite ι := not_finite_iff_infinite.mp hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * B / (c * δ))
    obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ι n
    have opposite := bound P
    rw [hP] at opposite
    exact hn.not_ge opposite
  letI := Fintype.ofFinite ι
  refine ⟨b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite, ?_⟩
  rw [Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis]
  simpa using bound (Finset.univ : Finset ι)
