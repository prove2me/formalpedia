-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.assemble_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:58:27.852301+00:00
-- url     : https://prove2.me/submissions/577efaa5-aa52-4ff3-bc10-6acdc8f6644a

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_c8.hex_fc.Thm_GlobalTheory_PsiLemmaCompare_assembleX_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution : Function.Bijective (OnePlusPowerCharacters.assemble k l) := by
  let T : Matrix (Fin l) (Fin l) k⸨X⸩ := Matrix.of fun m j => (((j : ℕ).choose m : ℕ) : k⸨X⸩)
  have hdet : T.det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · simp [T]
    · intro i j h
      simp only [T, Matrix.of_apply]
      rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from h), Nat.cast_zero]
  have hT : Function.Bijective T.mulVec :=
    ⟨Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det T).2 (hdet ▸ isUnit_one)),
     Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det T).2 (hdet ▸ isUnit_one))⟩
  have e : OnePlusPowerCharacters.assemble k l = assembleX k l ∘ T.mulVec := by
    funext y
    simp only [Function.comp, OnePlusPowerCharacters.assemble, assembleX, Matrix.mulVec, dotProduct, map_sum, map_mul, T,
      Matrix.of_apply, map_natCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, add_comm, add_pow]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun m => vv k ^ m * (((j : ℕ).choose m : ℕ) : k⸨X⸩))]
    simp only [one_pow, mul_one]
    refine Finset.sum_subset (Finset.range_subset_range.2 j.2) fun m _ hm => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hm), Nat.cast_zero, mul_zero]
  rw [e]
  exact (assembleX_bijective k l).comp hT
end GlobalTheory.PsiLemmaCompare
