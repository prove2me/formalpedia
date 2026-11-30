-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_isPairClass_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:44:25.446082+00:00
-- url     : https://prove2.me/submissions/18ec07e8-95d5-47b9-b6d4-c4089b7d7378

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_60.hex_50.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_lift_char
import Theorems.hex_7e.hex_86.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_defect
import Theorems.hex_93.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_defect_cocycle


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
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {a : (kbarT p K).V} (ha : ∀ g, (kbarT p K).rho g a = a) (χ : charGrp (GK p K)) :
    ∃ c, IsPairClass p K a χ c := by
  obtain ⟨t, ht, htχ⟩ := exists_lift_char χ
  obtain ⟨m, hm⟩ := exists_defect χ.1 t htχ
  obtain ⟨z, hz, hzv⟩ := exists_defect_cocycle (kbarT p K) ha ht hm
  exact ⟨_, t, m, z, hz, ht, htχ, hm, hzv, rfl⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
