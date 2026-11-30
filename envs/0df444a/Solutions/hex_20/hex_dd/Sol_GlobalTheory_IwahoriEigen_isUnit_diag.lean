-- Prove2me | solution 1 for GlobalTheory.IwahoriEigen.isUnit_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:07:36.051005+00:00
-- url     : https://prove2.me/submissions/b2d29ee0-267c-4d4c-b30a-3bbe3e1ae493

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_IwahoriEigen_isUnit_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.IwahoriEigen
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup Filter Topology WithZero
variable {F : Type} [Field F] [Valued F ℤᵐ⁰]
namespace GlobalTheory.IwahoriEigen
theorem _root_.solution {r : ℕ} (g : GL (Fin r) (Int F)) (hg : g ∈ iwahoriInt F r) (i : Fin r) :
    IsUnit ((g : Matrix (Fin r) (Fin r) (Int F)) i i) := by
  have h1 : (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maxId F)) g).val.BlockTriangular
    id := hg
  have h2 := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maxId F)) g).isUnit
  rw [Matrix.det_of_upperTriangular h1] at h2
  have h3 := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) h2
  have : Nontrivial (Int F ⧸ maxId F) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [Ideal.ne_top_iff_one]
    intro h
    have : Valued.v ((1 : Int F) : F) < (1 : ℤᵐ⁰) := h
    simp at this)
  rw [isUnit_iff]
  by_contra hn
  have h4 : (g : Matrix (Fin r) (Fin r) (Int F)) i i ∈ maxId F :=
    lt_of_le_of_ne ((g : Matrix (Fin r) (Fin r) (Int F)) i i).2 hn
  exact h3.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 h4)
end GlobalTheory.IwahoriEigen
