-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.secrecyDefect_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:07.86864+00:00
-- url     : https://prove2.me/submissions/2c1e8042-a3b1-469a-bf49-1c542f9cf099

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Theorems.hex_5f.hex_89.Thm_CVQKD_Parallel_Extraction_secrecyDefect_eq

noncomputable section

section
/-! Common linear quantum maps and finite substochastic classical processing. -/

open scoped BigOperators
namespace CVQKD.Parallel.Extraction
variable {Z K F V W : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Fintype K] in
private theorem pushforward_map (Φ : V →ₗ[ℝ] W) (h : Z → K) (x : Z → V) (k : K) :
    pushforward h (fun z => Φ (x z)) k = Φ (pushforward h x k) := by
  simp only [pushforward, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp
end CVQKD.Parallel.Extraction
end

/-! Common linear quantum maps and finite substochastic classical processing. -/
open scoped BigOperators
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V W : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem solution (Φ : V →ₗ[ℝ] W) (hΦ : ∀ x, ‖Φ x‖ = ‖x‖)
    (p : F → ℝ) (h : F → Z → K) (x : Z → V) :
    secrecyDefect p h (fun z => Φ (x z)) = secrecyDefect p h x := by
  rw [secrecyDefect_eq, secrecyDefect_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have he : pushforward (h f) (fun z => Φ (x z)) k -
      (Fintype.card K : ℝ)⁻¹ • ∑ z, Φ (x z) =
      Φ (pushforward (h f) x k - (Fintype.card K : ℝ)⁻¹ • ∑ z, x z) := by
    rw [pushforward_map, map_sub, map_smul, map_sum]
  rw [he, hΦ]
