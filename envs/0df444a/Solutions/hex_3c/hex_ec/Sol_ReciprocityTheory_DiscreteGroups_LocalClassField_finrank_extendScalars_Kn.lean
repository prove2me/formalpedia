-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.finrank_extendScalars_Kn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T15:09:55.701732+00:00
-- url     : https://prove2.me/submissions/b669aad9-e84d-44b2-a92b-dc01421104f7

import Definitions.hex_4e.hex_51.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtB
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Theorems.hex_24.hex_a4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finrank_unramified_extension
import Theorems.hex_8b.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_le_Kn
import Theorems.hex_ac.hex_9f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_le_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 Polynomial
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) :
    Module.finrank K (IntermediateField.extendScalars (le_Kn p K n)) = n :=
  (finrank_unramified_extension p K hK hn).1
end ReciprocityTheory.DiscreteGroups.LocalClassField
