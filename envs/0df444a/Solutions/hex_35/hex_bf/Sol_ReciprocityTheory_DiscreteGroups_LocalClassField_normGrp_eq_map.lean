-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normGrp_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:36.803499+00:00
-- url     : https://prove2.me/submissions/ee9621cb-3ec6-4ffe-8bd5-fc32ec4e2b33

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Theorems.hex_47.hex_28.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_ofK_injective
import Theorems.hex_04.hex_be.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_ofK_eq
import Theorems.hex_94.hex_f4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_normGrp_iff_exists
import Theorems.hex_d6.hex_44.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_ofK_eq
import Theorems.hex_0c.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_mem
import Theorems.hex_55.hex_72.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {L' : IntermediateField ℚ_[p] (PadicAlgCl p)} (hL' : FiniteDimensional ℚ_[p] L') (h : K ≤ L) (h' : L ≤ L')
    (ν : Lˣ →* Kˣ) (hν : ∀ b, ofK p K (Additive.ofMul (ν b)) = normHom p K L (ofK p L (Additive.ofMul b))) :
    normGrp p K L' = (normGrp p L L').map ν := by
  ext a
  rw [mem_normGrp_iff_exists, Subgroup.mem_map]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := exists_ofK_eq _ (normHom_mem (K := L) hL' h' _ (ofK_mem p L' (Additive.ofMul c)))
    refine ⟨b, (mem_normGrp_iff_exists b).2 ⟨c, hb⟩, Additive.ofMul.injective (ofK_injective ?_)⟩
    rw [hν, hb, normHom_trans hL' h h' _ (ofK_mem p L' _), hc]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := (mem_normGrp_iff_exists b).1 hb
    exact ⟨c, by rw [hν, hc, normHom_trans hL' h h' _ (ofK_mem p L' _)]⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
