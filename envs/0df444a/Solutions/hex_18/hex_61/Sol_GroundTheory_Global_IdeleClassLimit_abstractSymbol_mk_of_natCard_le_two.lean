-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_of_natCard_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:32.225892+00:00
-- url     : https://prove2.me/submissions/8d1e6830-bc37-47ff-a340-4fc1c1e85e4f

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Theorems.hex_b1.hex_2a.Thm_GroundTheory_Global_eq_of_ker_le_of_natCard_le_two
import Theorems.hex_59.hex_96.Thm_GroundTheory_Global_abelianization_of_injective
import Theorems.hex_2f.hex_a0.Thm_GroundTheory_Global_IdeleClassLimit_ideleSymbol_eq_one_of_abstractSymbol_eq_one
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
variable [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (hcard : Nat.card (L.1 ≃ₐ[K.1] L.1) ≤ 2)
    (hL : L.1 ≤ K.1 ⊔ maxCyclotomic) {y : IdeleGroup K.1} (hy : ideleSymbol K.1 L.1 y ≠ 1)
    (x : IdeleGroup K.1) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 x) = Abelianization.of (ideleSymbol K.1 L.1 x) := by
  have hB : Nat.card (Abelianization (L.1 ≃ₐ[K.1] L.1)) ≤ 2 :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective (s := commutator _))).trans hcard
  have h := eq_of_ker_le_of_natCard_le_two hB
    (f := (abstractSymbol K L).comp (IdeleClassGroup.mk K.1))
    (g := Abelianization.of.comp (ideleSymbol K.1 L.1)) (y := y)
    (fun z hz ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        ideleSymbol_eq_one_of_abstractSymbol_eq_one K L hL hz, map_one])
    (fun h1 ↦ hy (abelianization_of_injective (by rw [MonoidHom.comp_apply] at h1; rw [h1, map_one])))
  exact congrArg (fun f : IdeleGroup K.1 →* Abelianization (L.1 ≃ₐ[K.1] L.1) ↦ f x) h
end GroundTheory.Global.IdeleClassLimit
