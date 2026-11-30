-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.exists_gen_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:53:01.610458+00:00
-- url     : https://prove2.me/submissions/d3a56ae7-ec49-46aa-a3b1-84094441a3dc

import Mathlib
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Theorems.hex_10.hex_46.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_qz_mem_zmultiples


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
theorem _root_.solution {G : Type} [Group G] [Finite G] (f : Additive G →+ QZ) (hf : Injective f) :
    ∃ g₀ : G, ∀ g, g ∈ Subgroup.zpowers g₀ := by
  have hn : 0 < Nat.card (Additive G) := Nat.card_pos
  have hmem : ∀ g, f g ∈ AddSubgroup.zmultiples
      (QuotientAddGroup.mk ((1 : ℚ) / (Nat.card (Additive G) : ℕ)) : QZ) := fun g =>
    qz_mem_zmultiples hn _ (by rw [← map_nsmul, card_nsmul_eq_zero', map_zero])
  have hf' : Injective (f.codRestrict _ hmem) := fun a b h => hf (congrArg Subtype.val h)
  have h1 : IsAddCyclic (Additive G) := isAddCyclic_of_injective _ hf'
  have h2 : IsCyclic G := isAddCyclic_additive_iff.1 h1
  exact IsCyclic.exists_generator
end ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
