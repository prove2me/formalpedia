-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_rowA_pow_mul_rowB_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:56:41.193656+00:00
-- url     : https://prove2.me/submissions/0732b14d-b6fa-4f89-ba21-b6e45cd0aadd

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_mul
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_pow_mem
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_pow
import Theorems.hex_f2.hex_7e.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_rowA_mem
import Theorems.hex_be.hex_38.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_rowB_mem
import Theorems.hex_96.hex_1a.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_one_rowA
import Theorems.hex_92.hex_32.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_one_rowB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SlPAct
namespace GlobalTheory.HeckeFamilyMatrices.SlPAct
theorem _root_.solution (g h : Matrix (Fin 2) (Fin 2) ℤ) (a b : ℕ) :
    slP (a + b) h (rowA g ^ a * rowB g ^ b) = rowA (g * h) ^ a * rowB (g * h) ^ b := by
  rw [polySlash_mul h (pow_mem (rowA_mem g)) (pow_mem (rowB_mem g)), polySlash_pow h (rowA_mem g),
    polySlash_pow h (rowB_mem g), polySlash_one_rowA, polySlash_one_rowB]
end GlobalTheory.HeckeFamilyMatrices.SlPAct
