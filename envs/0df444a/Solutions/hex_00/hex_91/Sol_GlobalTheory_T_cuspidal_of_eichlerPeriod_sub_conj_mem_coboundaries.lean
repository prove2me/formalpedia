-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_of_eichlerPeriod_sub_conj_mem_coboundaries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:55:52.049274+00:00
-- url     : https://prove2.me/submissions/9bf978e0-a6e3-4e5d-9638-5e519dac8daa

import Mathlib
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_8b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundariesStatement
import Theorems.hex_aa.hex_86.Thm_GlobalTheory_HeckeFamilyMatrices_cuspidal_of_per_sub_cj_mem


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℕ), 5 ≤ N → Γ ≤ CongruenceSubgroup.Gamma1 N → Γ.FiniteIndex → 3 ≤ k → ∀ (f : ModularForm Γ (k : ℤ)) (h : CuspForm Γ (k : ℤ)), per Γ (k - 2) ⇑f - cj (per Γ (k - 2) ⇑h) ∈ B1 Γ (k - 2) → ∃ f' : CuspForm Γ (k : ℤ), ⇑f' = ⇑f := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.cuspidal_of_per_sub_cj_mem | exact GlobalTheory.HeckeFamilyMatrices.cuspidal_of_per_sub_cj_mem | (intros; apply GlobalTheory.HeckeFamilyMatrices.cuspidal_of_per_sub_cj_mem <;> assumption)
end _root_.GlobalTheory.T
