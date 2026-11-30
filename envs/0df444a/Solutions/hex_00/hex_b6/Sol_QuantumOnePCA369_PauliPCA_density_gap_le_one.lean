-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.density_gap_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:26.513496+00:00
-- url     : https://prove2.me/submissions/ef534390-8d5e-4f1b-8c01-c29386ea79e5

import Mathlib
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.DGaux
theorem density_spectrum {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (i0 i1 : Fin (Fintype.card (Fin d))) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) :
    1 - hρ.isHermitian.eigenvalues₀ i0 =
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i0), hρ.isHermitian.eigenvalues₀ j ∧
      0 ≤ 1 - hρ.isHermitian.eigenvalues₀ i0 ∧
      0 ≤ hρ.isHermitian.eigenvalues₀ i1 ∧
      0 ≤ hρ.isHermitian.eigenvalues₀ i0 - hρ.isHermitian.eigenvalues₀ i1 ∧
      hρ.isHermitian.eigenvalues₀ i0 - hρ.isHermitian.eigenvalues₀ i1 ≤ 1 := by
  set hH := hρ.isHermitian
  set f := hH.eigenvalues₀
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin d))) (β := Fin d)
    (Fintype.card_fin _)
  have hf : ∀ j, hH.eigenvalues (e j) = f j := by
    intro j; simp [IsHermitian.eigenvalues, f, e]
  have hf0 : ∀ j, 0 ≤ f j := fun j => (hf j) ▸ hρ.eigenvalues_nonneg (e j)
  have htr' : (1 : ℝ) = ∑ j, f j := by
    have := congrArg Complex.re htr
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum] at this
    simp only [Complex.ofReal_re, Complex.one_re] at this
    rw [← this, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => hf j
  have hsplit : ∑ j, f j = f i0 + ∑ j ∈ Finset.univ.filter (fun j => j ≠ i0), f j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j = i0)]
    congr 1
    rw [Finset.filter_eq' Finset.univ i0, if_pos (Finset.mem_univ _), Finset.sum_singleton]
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i0), f j :=
    Finset.sum_nonneg fun j _ => hf0 j
  have hanti : f i1 ≤ f i0 := hH.eigenvalues₀_antitone (by
    show (i0 : ℕ) ≤ i1; omega)
  refine ⟨by linarith, by linarith, hf0 i1, by linarith, by linarith [hf0 i1]⟩
end QuantumOnePCA369.PauliPCA.DGaux
theorem solution :
    ∀ {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef), ρ.trace = 1 → ∀ (i0 i1 : Fin (Fintype.card (Fin d))), (i0 : ℕ) = 0 → (i1 : ℕ) = 1 → 1 - hρ.isHermitian.eigenvalues₀ i0 = ∑ j ∈ Finset.univ.filter (fun j => j ≠ i0), hρ.isHermitian.eigenvalues₀ j ∧ 0 ≤ 1 - hρ.isHermitian.eigenvalues₀ i0 ∧ 0 ≤ hρ.isHermitian.eigenvalues₀ i1 ∧ 0 ≤ hρ.isHermitian.eigenvalues₀ i0 - hρ.isHermitian.eigenvalues₀ i1 ∧ hρ.isHermitian.eigenvalues₀ i0 - hρ.isHermitian.eigenvalues₀ i1 ≤ 1 := by
  intro d ρ hρ htr i0 i1 h0 h1
  exact QuantumOnePCA369.PauliPCA.DGaux.density_spectrum ρ hρ htr i0 i1 h0 h1
