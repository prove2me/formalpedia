-- Prove2me | solution 1 for GroundTheory.LocalField.isUnramifiedSubextension_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T07:19:55.75724+00:00
-- url     : https://prove2.me/submissions/5f1fdc9a-4aff-4c32-b7c8-9eb08e4550b9

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Theorems.hex_07.hex_3d.Thm_GroundTheory_LocalField_adjoin_gen_eq_top
import Theorems.hex_20.hex_b6.Thm_GroundTheory_LocalField_finiteExtensionStructure_isNonarchimedeanLocalField
import Theorems.hex_bb.hex_58.Thm_GroundTheory_LocalField_finiteExtensionStructure_valuativeExtension
import Theorems.hex_80.hex_eb.Thm_GroundTheory_LocalField_finrank_eq_of_adjoin_eq_top
import Theorems.hex_2c.hex_b5.Thm_GroundTheory_LocalField_natCast_card_pow_sub_one_ne_zero
import Theorems.hex_11.hex_6d.Thm_GroundTheory_LocalField_ramificationIndex_eq_one_of_adjoin_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ksep : Type*} [Field Ksep] [Algebra K Ksep]
namespace GroundTheory.LocalField
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) {ζ : Ksep}
    (hζ : IsPrimitiveRoot ζ (Nat.card 𝓀[K] ^ n - 1)) :
    IsUnramifiedSubextension K⟮ζ⟯ ∧ Module.finrank K K⟮ζ⟯ = n := by
  have hm := natCast_card_pow_sub_one_ne_zero (K := K) hn
  have hpos : 0 < Nat.card 𝓀[K] ^ n - 1 := by
    have := Nat.one_lt_pow hn (one_lt_card_residueField K)
    omega
  have hint : IsIntegral K ζ := (hζ.isIntegral hpos).tower_top
  have hfin : FiniteDimensional K K⟮ζ⟯ := adjoin.finiteDimensional hint
  have hζ' : IsPrimitiveRoot (AdjoinSimple.gen K ζ) (Nat.card 𝓀[K] ^ n - 1) :=
    hζ.of_map_of_injective (f := K⟮ζ⟯.val) Subtype.val_injective
  have htop := adjoin_gen_eq_top (K := K) ζ
  refine ⟨⟨hfin, fun _ _ _ _ ↦ ramificationIndex_eq_one_of_adjoin_eq_top hζ' hm htop⟩, ?_⟩
  let := (finiteExtensionStructure K K⟮ζ⟯).rel
  let := (finiteExtensionStructure K K⟮ζ⟯).top
  have := finiteExtensionStructure_isNonarchimedeanLocalField K K⟮ζ⟯
  have := finiteExtensionStructure_valuativeExtension K K⟮ζ⟯
  exact finrank_eq_of_adjoin_eq_top hn hζ' htop
end GroundTheory.LocalField
