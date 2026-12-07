-- Prove2me | solution 2 for GlobalTheory.CxTowerTwo.h1_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:09:18.151625+00:00
-- url     : https://prove2.me/submissions/44aef602-b9d9-4c6b-8267-b1a4583b63b3

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C₁ : Type u} [Category.{0} C₁] {C₂ : Type u'} [Category.{0} C₂]
variable {K : Cx C₁} {K' : Cx C₂} (m : CxMap K K')
theorem solution (c : K.Z1) : m.h1 (QuotientAddGroup.mk c) = QuotientAddGroup.mk (m.z1 c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
