-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsPairClass.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:53.962508+00:00
-- url     : https://prove2.me/submissions/6a0b04f0-69cf-43eb-887c-8d431398708c

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_c7.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique_of_inv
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
namespace IsPairClass
theorem _root_.solution {a : Kˣ} {χ : charGrp (GK p K)} {c c' : Br p K}
    (h : IsPairClass p K (ofK p K (Additive.ofMul a)) χ c)
    (h' : IsPairClass p K (ofK p K (Additive.ofMul a)) χ c') : c = c' :=
  IsPairClass.unique_of_inv (fun g => kbarT_rho_ofK g _) h h'
end IsPairClass
end ReciprocityTheory.DiscreteGroups.LocalClassField
