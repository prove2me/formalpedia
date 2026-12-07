-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.homEquivUnits_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:39:01.829132+00:00
-- url     : https://prove2.me/submissions/eaa8c08a-af17-4ed9-b3dc-adaefcf238f3

import Mathlib
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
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
variable (A : Type) [AddCommGroup A] [Finite A]
theorem solution (χ : A →+ QZ) (a : A) :
    Multiplicative.toAdd ((homEquivUnits A χ (Multiplicative.ofAdd a) : (Multiplicative QZ)ˣ) : Multiplicative QZ) = χ a := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
