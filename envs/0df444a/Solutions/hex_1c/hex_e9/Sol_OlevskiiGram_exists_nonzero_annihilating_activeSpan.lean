-- Prove2me | solution 1 for OlevskiiGram.exists_nonzero_annihilating_activeSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:53:09.643748+00:00
-- url     : https://prove2.me/submissions/93ddab0b-80df-48de-aa3b-91617a3febe1

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_10.hex_17.Thm_OlevskiiGram_realDot_dualRepresenter
import Theorems.hex_50.hex_23.Thm_OlevskiiGram_dualRepresenter_ne_zero

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ)
    (hproper : activeConstraintSpan a x ≠ ⊤) :
    ∃ h : n → ℝ,
      h ≠ 0 ∧ ∀ j, |realDot x (a j)| = 1 → realDot h (a j) = 0 := by
  classical
  have hlt : activeConstraintSpan a x < ⊤ := lt_top_iff_ne_top.mpr hproper
  rcases Submodule.exists_le_ker_of_lt_top (activeConstraintSpan a x) hlt with
    ⟨φ, hφne, hleker⟩
  refine ⟨dualRepresenter φ, dualRepresenter_ne_zero hφne, ?_⟩
  intro j hj
  have haj_mem : a j ∈ activeConstraintSpan a x := by
    exact Submodule.subset_span ⟨j, rfl, hj⟩
  have hφaj : φ (a j) = 0 := hleker haj_mem
  simpa [hφaj] using realDot_dualRepresenter φ (a j)
end OlevskiiGram
