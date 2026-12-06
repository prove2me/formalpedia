-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:53.684539+00:00
-- url     : https://prove2.me/submissions/bc47c073-bbf0-452f-85f7-690a1e30db2d

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c7.hex_f8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunctA
import Definitions.hex_e5.hex_b2.Def_ReciprocityTheory_GroupCohomology_InnerHolds
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Theorems.hex_86.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_invBr_cor
import Theorems.hex_d8.hex_d3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_cor_pairBr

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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (b : Lˣ) (a : Kˣ)
    (ha : ofK p K (Additive.ofMul a) = normHom p K L (ofK p L (Additive.ofMul b))) (χ : charGrp (GK p K)) :
    pairK p K a χ = pairK p L b (resChar h χ) := by
  obtain ⟨cor, hcor, hpr⟩ := exists_cor_pairBr hK hL h
  unfold pairK
  rw [← hpr b a ha χ, invBr_cor hK hL h cor hcor]
end ReciprocityTheory.DiscreteGroups.LocalClassField
