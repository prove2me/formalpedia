-- Prove2me | solution 1 for Kakeya.sum_range_f_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:56:28.499093+00:00
-- url     : https://prove2.me/submissions/fbdb5b30-bdbd-4656-8dfe-64dce56a8757

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution {i N : ℕ} (hiN : i ≤ N) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 N, 0 ≤ f k) :
    ∑ j ∈ Finset.range i, f (i - j) ≤ ∑ k ∈ Finset.Icc 1 N, f k := by
  have hinj : Set.InjOn (fun j : ℕ => i - j) ↑(Finset.range i) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only at hab
    omega
  have hsub : (Finset.range i).image (fun j : ℕ => i - j) ⊆ Finset.Icc 1 N := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    simp only [Finset.mem_Icc]
    omega
  calc ∑ j ∈ Finset.range i, f (i - j)
      = ∑ k ∈ (Finset.range i).image (fun j : ℕ => i - j), f k :=
        (Finset.sum_image (f := f) (g := fun j : ℕ => i - j) (s := Finset.range i) hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hf k hk)
