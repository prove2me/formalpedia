-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.exists_le_sup_rootsOfUnityField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:26:51.378637+00:00
-- url     : https://prove2.me/submissions/94410f1e-973c-4e75-a584-3ef4fe0b57d2

import Mathlib
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Theorems.hex_18.hex_a0.Thm_GroundTheory_Global_CyclotomicSymbol_rootsOfUnityField_le_mul
import Theorems.hex_2b.hex_ac.Thm_GroundTheory_Global_Cyclotomic_maxCyclotomic_eq_iSup
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (K L : FiniteSubfield) (hL : L.1 ≤ K.1 ⊔ maxCyclotomic) :
    ∃ m : ℕ+, L.1 ≤ K.1 ⊔ rootsOfUnityField m := by
  obtain ⟨α, hα⟩ : ∃ α : L.1,
      @IntermediateField.adjoin ℚ _ (↥L.1) _ (IntermediateField.algebra' L.1) {α} = ⊤ := by
    have e : IntermediateField.algebra' L.1 = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    rw [e]
    exact Field.exists_primitive_element ℚ L.1
  have hdir : Directed (· ≤ ·) fun m : ℕ+ ↦ K.1 ⊔ rootsOfUnityField m := fun m n ↦
    ⟨m * n, sup_le_sup_left (rootsOfUnityField_le_mul m n) _,
      sup_le_sup_left (by rw [mul_comm]; exact rootsOfUnityField_le_mul n m) _⟩
  have hmem : (α : ℚ̄) ∈ ⨆ m : ℕ+, K.1 ⊔ rootsOfUnityField m := by
    rw [← sup_iSup, ← maxCyclotomic_eq_iSup]
    exact hL α.2
  rw [← SetLike.mem_coe, coe_iSup_of_directed hdir, Set.mem_iUnion] at hmem
  obtain ⟨m, hm⟩ := hmem
  refine ⟨m, fun y hy ↦ ?_⟩
  have hy' : y ∈ (@IntermediateField.adjoin ℚ _ (↥L.1) _ (IntermediateField.algebra' L.1) {α}).map
      L.1.val :=
    ⟨⟨y, hy⟩, by rw [hα]; trivial, rfl⟩
  rw [adjoin_map, Set.image_singleton] at hy'
  exact adjoin_simple_le_iff.2 hm hy'
end GroundTheory.Global.CyclotomicSymbol
