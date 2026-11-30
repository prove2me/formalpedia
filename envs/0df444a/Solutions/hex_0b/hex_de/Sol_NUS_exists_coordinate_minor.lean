-- Prove2me | solution 1 for NUS.exists_coordinate_minor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:28:43.881051+00:00
-- url     : https://prove2.me/submissions/9c74ad0a-7b01-4db9-b821-cfdf8439653f

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_91.hex_b9.Thm_NUS_exists_indep_family_of_finrank

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    {d : ℕ} (g : Fin d → (κ → F)) (hg : LinearIndependent F g) :
    ∃ c : Fin d ↪ κ, (Matrix.of fun i j => g i (c j)).det ≠ 0 := by
  classical
  let A : Matrix (Fin d) κ F := g
  have hrank : A.rank = d := by
    have h := hg.rank_matrix
    simpa only [A, Fintype.card_fin] using h
  have hspan : d ≤ Module.finrank F
      (Submodule.span F (Set.range (fun k : κ => A.col k))) := by
    rw [← A.rank_eq_finrank_span_cols, hrank]
  obtain ⟨c, hc⟩ := exists_indep_family_of_finrank (fun k : κ => A.col k) d hspan
  have cinj : Function.Injective c := by
    intro i j hij
    apply hc.injective
    simp [hij]
  refine ⟨⟨c, cinj⟩, ?_⟩
  let B : Matrix (Fin d) (Fin d) F := Matrix.of fun i j => g i (c j)
  have hcols : LinearIndependent F (fun j => B.col j) := by
    change LinearIndependent F (fun j i => g i (c j))
    have heq : (fun j => A.col (c j)) = (fun j i => g i (c j)) := by
      funext j i
      rfl
    rw [← heq]
    exact hc
  have hu : IsUnit B := Matrix.linearIndependent_cols_iff_isUnit.mp hcols
  exact (B.isUnit_iff_isUnit_det.mp hu).ne_zero
end NUS
