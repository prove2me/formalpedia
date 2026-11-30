-- Prove2me | solution 1 for GlobalTheory.Inertia.posIndex_eq_card_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T05:28:47.044424+00:00
-- url     : https://prove2.me/submissions/ebae345f-b592-40cd-a99e-e21b751c127c

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_27.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_PosIndexMapEqCardOfCongrDiagonal
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_2d.hex_b0.Thm_GlobalTheory_Inertia_posIndex_eq_card_of_congr_diagonal
import Theorems.hex_4a.hex_72.Thm_GlobalTheory_Inertia_exists_congr_diagonal_eigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.Inertia.negIndex_neg

set_option autoImplicit false
open GlobalTheory GlobalTheory.Inertia
open Module Matrix ReciprocityTheory.ChartRestriction.G
open scoped ComplexConjugate
variable {n m : Type*} [Fintype n] [Fintype m]
variable [DecidableEq n]
namespace GlobalTheory.Inertia
theorem _root_.solution {G : Matrix n n ℂ} (hG : G.IsHermitian) :
    posIndex G = (Finset.univ.filter fun k => 0 < hG.eigenvalues k).card := by
  obtain ⟨P, hP, hd⟩ := exists_congr_diagonal_eigenvalues hG
  rw [posIndex_eq_card_of_congr_diagonal hP hd]
  simp
end GlobalTheory.Inertia
