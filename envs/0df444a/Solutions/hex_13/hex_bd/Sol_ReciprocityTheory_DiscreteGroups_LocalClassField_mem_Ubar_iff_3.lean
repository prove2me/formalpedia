-- Prove2me | solution 3 for ReciprocityTheory.DiscreteGroups.LocalClassField.mem_Ubar_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:58.558635+00:00
-- url     : https://prove2.me/submissions/385cea67-0d7a-48ce-a996-12ce9edbefed

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
import Definitions.hex_9a.hex_52.Def_ReciprocityTheory_GroupCohomology_CardLenStatement
import Definitions.hex_15.hex_7c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KbarRepContAction
import Definitions.hex_16.hex_27.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Herbrand
import Definitions.hex_77.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrDefs
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem solution (x : KbarMult p) : x ∈ Ubar p ↔ vbar p x = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Ubar; try unfold vbar; first | tauto | simp_all | grind | aesop)
