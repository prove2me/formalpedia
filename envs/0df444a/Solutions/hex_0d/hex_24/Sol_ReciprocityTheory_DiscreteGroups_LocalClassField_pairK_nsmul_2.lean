-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:53.62774+00:00
-- url     : https://prove2.me/submissions/c141b145-fda4-4095-bbf1-41a03a4b8e53

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_b3.hex_6b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_add
import Theorems.hex_c2.hex_87.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_zero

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
theorem _root_.solution (a : Kˣ) (n : ℕ) (χ : charGrp (GK p K)) : pairK p K a (n • χ) = n • pairK p K a χ := by
  induction n with
  | zero => rw [zero_smul, pairK_zero, zero_smul]
  | succ n ih => rw [succ_nsmul, pairK_add, ih, succ_nsmul]
end ReciprocityTheory.DiscreteGroups.LocalClassField
