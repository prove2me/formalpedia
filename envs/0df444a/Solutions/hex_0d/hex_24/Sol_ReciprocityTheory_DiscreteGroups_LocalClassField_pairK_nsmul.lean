-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:55:37.596957+00:00
-- url     : https://prove2.me/submissions/5e03ac35-8f6d-404a-b204-ed3b16689090

import Theorems.hex_b3.hex_6b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_add
import Theorems.hex_c2.hex_87.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_zero
import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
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

theorem solution (a : Kˣ) (n : ℕ) (χ : charGrp (GK p K)) : pairK p K a (n • χ) = n • pairK p K a χ := by
  induction n with
  | zero => simp only [zero_nsmul, pairK_zero]
  | succ n ih => simp only [succ_nsmul, pairK_add, ih]
