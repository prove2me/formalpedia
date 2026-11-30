-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_character_ne_zero_of_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:05.743547+00:00
-- url     : https://prove2.me/submissions/2f461aed-d80c-4b7d-ba2c-6575a5af721f

import Mathlib
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Theorems.hex_cd.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_hom_QZ_ne_zero
import Theorems.hex_a2.hex_a1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pullChar_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 Function
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {A : Type} [AddCommGroup A] (π : Additive G →+ A)
  (hc : IsLocallyConstant fun g : G => π (Additive.ofMul g))
variable {π}
include hc
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution [Finite A] (g : G) (hg : π (Additive.ofMul g) ≠ 0) :
    ∃ χ : charGrp G, (∀ g : G, π (Additive.ofMul g) = 0 → χ.1 (Additive.ofMul g) = 0) ∧ χ.1 (Additive.ofMul g) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_hom_QZ_ne_zero hg
  exact ⟨pullChar π hc ψ, fun g hg => by rw [pullChar_apply, hg, map_zero], hψ⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
