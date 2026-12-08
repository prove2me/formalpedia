-- Prove2me | solution 3 for ReciprocityTheory.DiscreteGroups.LocalClassField.Kummer.power_map_h0_unitsToInvariants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:55:49.273262+00:00
-- url     : https://prove2.me/submissions/3f94ac56-fb12-4b8c-b86f-a0ac178ba3a6

import Definitions.hex_65.hex_ba.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KummerA
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_11.hex_e4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Kummer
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
open ReciprocityTheory.DiscreteGroups.LocalClassField.Kummer
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ) [NeZero n]
theorem solution (b : Kˣ) :
    (pP p K n).h0 (unitsToInvariants' p K (Additive.ofMul b)) = unitsToInvariants' p K (Additive.ofMul (b ^ n)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold unitsToInvariants; try unfold Additive.ofMul; first | rfl | ring | abel | norm_num | simp_all | grind)
