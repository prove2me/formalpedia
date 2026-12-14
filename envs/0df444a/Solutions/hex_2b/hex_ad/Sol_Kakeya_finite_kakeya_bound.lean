-- Prove2me | solution 1 for Kakeya.finite_kakeya_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:01:07.863353+00:00
-- url     : https://prove2.me/submissions/83ce49ff-4684-4a4d-96ce-2a6028e1c790

/-
Kakeya/FiniteKakeya.lean

Layer B: the finite / discretised Kakeya estimate.

The engine is `Kakeya.second_moment`.  Applying it to a family of `N` thin tubes of
area `c` whose total pairwise overlap is at most `M` gives

  |⋃ᵢ Tᵢ| ≥ (N · c)² / M,

which for the geometric input of `Kakeya.Tubes` (`N ≈ 1/δ` directions, `c = 2δ`,
`M ≲ log (1/δ)`) yields Córdoba's bound `|⋃ᵢ Tᵢ| ≳ 1 / log (1/δ)`.
-/
import Mathlib
import Theorems.hex_5b.hex_6b.Thm_Kakeya_second_moment

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Finset

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Finset

open Kakeya



theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Type*}
    [Fintype ι] (T : ι → Set α) (hT : ∀ i, MeasurableSet (T i)) (Nc M : ℝ≥0∞)
    (h1 : Nc ≤ ∑ i, μ (T i)) (h2 : (∑ i, ∑ j, μ (T i ∩ T j)) ≤ M) :
    Nc ^ 2 ≤ M * μ (⋃ i, T i) := by
  calc Nc ^ 2 ≤ (∑ i, μ (T i)) ^ 2 := by gcongr
    _ ≤ (∑ i, ∑ j, μ (T i ∩ T j)) * μ (⋃ i, T i) := second_moment μ T hT
    _ ≤ M * μ (⋃ i, T i) := by gcongr
