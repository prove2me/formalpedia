-- Prove2me | solution 1 for OlevskiiGram.trace_posPart_eq_sum_initialSegment_of_sorted_signs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:56:19.311139+00:00
-- url     : https://prove2.me/submissions/32367f59-151e-430b-a568-45479c247620

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_4f.hex_eb.Thm_OlevskiiGram_sum_posPart_eq_sum_initialSegment_of_signs

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N m : ℕ} (hN : m + 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (htracePosParts :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      (A⁺).trace = ∑ i : Fin N, (hT.eigenvalues hn i)⁺)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (hnonpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ i : Fin N, m + 1 ≤ (i : ℕ) → hT.eigenvalues hn i ≤ 0) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
      finrank_euclideanSpace_fin
    (A⁺).trace = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r) := by
  intro hT hn
  rw [htracePosParts]
  exact sum_posPart_eq_sum_initialSegment_of_signs hN
    (fun i : Fin N => hT.eigenvalues hn i) hpos hnonpos
end OlevskiiGram
