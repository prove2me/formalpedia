-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normHom_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:22.300394+00:00
-- url     : https://prove2.me/submissions/dc77d8bc-e4c0-425e-b927-08059967a405

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_81.hex_60.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenA
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Theorems.hex_a9.hex_40.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_mem_multiplicative_group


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
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (y : KbarMult p) (hy : y ∈ multOf p L) :
    normHom p K L y ∈ multOf p K := normHom_mem_multiplicative_group hL y hy
end ReciprocityTheory.DiscreteGroups.LocalClassField
