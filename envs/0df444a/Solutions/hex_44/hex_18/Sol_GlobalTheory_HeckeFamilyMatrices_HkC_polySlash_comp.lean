-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:53:44.285848+00:00
-- url     : https://prove2.me/submissions/61af2cac-3abd-4441-9d0a-6fcc57f9aa5f

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_46.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_monomial
import Theorems.hex_f3.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_natDegree_lA
import Theorems.hex_ed.hex_5d.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_natDegree_lB
import Theorems.hex_37.hex_03.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_mul
import Theorems.hex_98.hex_b0.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_pow
import Theorems.hex_50.hex_f1.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_one_num
import Theorems.hex_97.hex_37.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_one_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution (w : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) (hp : p.natDegree ≤ w) :
    slP w h (slP w g p) = slP w (g * h) p := by
  conv_lhs => rw [as_sum_range' p (w + 1) (by omega)]
  conv_rhs => rw [as_sum_range' p (w + 1) (by omega)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [polySlash_monomial _ _ _ _ (by omega), polySlash_monomial _ _ _ _ (by omega), C_mul', map_smul, C_mul']
  congr 1
  obtain ⟨j, rfl⟩ : ∃ j, w = k + j := ⟨w - k, by omega⟩
  rw [Nat.add_sub_cancel_left,
    polySlash_mul h k j _ _ ((natDegree_pow_le_of_le k (natDegree_lA g)).trans (by omega))
      ((natDegree_pow_le_of_le j (natDegree_lB g)).trans (by omega))]
  have hA := polySlash_pow h 1 (lA g) (natDegree_lA g) k
  have hB := polySlash_pow h 1 (lB g) (natDegree_lB g) j
  rw [one_mul] at hA hB
  rw [hA, hB, polySlash_one_num, polySlash_one_denom]
end GlobalTheory.HeckeFamilyMatrices.HkC
