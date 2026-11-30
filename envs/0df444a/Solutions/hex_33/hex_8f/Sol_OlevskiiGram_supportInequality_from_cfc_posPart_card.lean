-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_cfc_posPart_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:56:36.156127+00:00
-- url     : https://prove2.me/submissions/4a07c45a-726d-411f-9e38-ec480ef79fc2

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_cd.hex_71.Thm_OlevskiiGram_antitone_fin_nonpos_or_initial_nonneg_segment
import Theorems.hex_e2.hex_73.Thm_OlevskiiGram_supportInequality_from_cfc_posPart_sorted_signs_card
import Theorems.hex_2e.hex_a4.Thm_OlevskiiGram_supportInequality_of_cfc_posPart_trace_zero_card
import Theorems.hex_56.hex_b3.Thm_P2M_OlevskiiGram_trace_posPart_eq_sum_eigenvalues__7745c51eb1df


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (hSym : RealSymmetric A) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  classical
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (realSymmetric_isHermitian A hSym)
  let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
    finrank_euclideanSpace
  have hcut :=
    antitone_fin_nonpos_or_initial_nonneg_segment
      (fun i : Fin (Fintype.card d) => hT.eigenvalues hn i)
      (hT.eigenvalues_antitone hn)
  rcases hcut with hall | ⟨m, hN, hpos, hnonpos⟩
  · refine supportInequality_of_cfc_posPart_trace_zero_card A hSym ?_
    rw [trace_posPart_eq_sum_eigenvalues₀ A hSym]
    apply Finset.sum_eq_zero
    intro i _hi
    exact posPart_eq_zero.mpr (hall i)
  · exact supportInequality_from_cfc_posPart_sorted_signs_card
      hN A hSym hpos hnonpos
end OlevskiiGram
