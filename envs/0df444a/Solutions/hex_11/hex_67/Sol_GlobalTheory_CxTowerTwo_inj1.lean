-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.inj1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:55.38157+00:00
-- url     : https://prove2.me/submissions/1e05410c-696a-4756-8602-30491b9b3149

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
import Theorems.hex_33.hex_5d.Thm_GlobalTheory_CxTowerTwo_h1_mk
import Theorems.hex_6c.hex_22.Thm_GlobalTheory_CxTowerTwo_h1_mk_eq_zero_iff_exists_d0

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
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (h : Function.Injective m.h1) (x : K.T1) (hx : x ∈ K.Z1) (w : K'.M0.c0)
    (hw : m.p1 x = K'.D0 w) : ∃ v, K.D0 v = x := by
  have e : m.h1 (QuotientAddGroup.mk ⟨x, hx⟩) = m.h1 0 := by
    rw [map_zero, h1_mk, h1_mk_eq_zero_iff_exists_d0]; exact ⟨w, hw.symm⟩
  exact (h1_mk_eq_zero_iff_exists_d0 _).1 (h e)
end GlobalTheory.CxTowerTwo
