-- Prove2me | solution 1 for BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges_le
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T05:49:22.963365+00:00
-- url     : https://prove2.me/submissions/7cc5f970-f057-40e8-87fc-1c10d8d786bf

-- Generated from ChapterDirectSumEdge.lean — solution of BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges_le
import Mathlib
import Definitions.hex_49.hex_89.Def_ChapterDirectSumEdge
import Theorems.hex_e3.hex_9a.Thm_BookProof_DirectSumEdge_dsOp_edge_of_fibre_edges
open BookProof.DirectSumEdge




open BookProof.FarisLavine BookProof.DirectSumEsa

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] {D : ∀ i, Submodule ℂ (G i)}

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] {D : ∀ i, Submodule ℂ (G i)}

set_option maxHeartbeats 1000000 in
theorem solution (H : ∀ i, D i →ₗ[ℂ] G i) (nu : ℝ) (nus : ι → ℝ)
    (hle : ∀ i, nu ≤ nus i)
    (hedge : ∀ i (u : D i), nus i * ‖(u : G i)‖ ^ 2 ≤ quadForm (H i) u) (x : dsCore D) :
    nu * ‖(x : lp G 2)‖ ^ 2 ≤ quadForm (dsOp H) x := by

  refine dsOp_edge_of_fibre_edges H nu (fun i u => le_trans ?_ (hedge i u)) x
  exact mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
