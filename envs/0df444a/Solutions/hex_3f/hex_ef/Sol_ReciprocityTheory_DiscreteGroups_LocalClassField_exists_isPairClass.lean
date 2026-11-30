-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_isPairClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:55:03.253386+00:00
-- url     : https://prove2.me/submissions/97554ad1-d25b-474a-8062-c85e899544c6

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_40.hex_f5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isPairClass_of_inv
import Theorems.hex_49.hex_00.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbarT_rho_ofK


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
theorem _root_.solution (a : Kˣ) (χ : charGrp (GK p K)) :
    ∃ c, IsPairClass p K (ofK p K (Additive.ofMul a)) χ c :=
  exists_isPairClass_of_inv (fun g => kbarT_rho_ofK g _) χ
end ReciprocityTheory.DiscreteGroups.LocalClassField
