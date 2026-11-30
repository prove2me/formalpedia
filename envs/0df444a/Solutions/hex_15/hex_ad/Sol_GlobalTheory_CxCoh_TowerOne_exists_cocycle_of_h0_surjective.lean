-- Prove2me | solution 1 for GlobalTheory.CxCoh.TowerOne.exists_cocycle_of_h0_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:20:52.728424+00:00
-- url     : https://prove2.me/submissions/70b569ee-e1cc-4503-bad9-fb4b5b8940fe

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_e9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1BijectiveOfExhaustingFiltration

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
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.TowerOne
universe u u'
variable {C : Type u} [Category.{0} C] {C' : Type u'} [Category.{0} C'] {K : Cx C} {K' : Cx C'}
namespace GlobalTheory.CxCoh.TowerOne
theorem _root_.solution (m : CxMap K K') (hm : Function.Surjective m.h0) (g' : K'.M0.c0)
    (hg : K'.D0 g' = 0) : ∃ g, K.D0 g = 0 ∧ m.p0 g = g' := by
  obtain ⟨⟨g, hg0⟩, h⟩ := hm ⟨g', hg⟩
  exact ⟨g, hg0, congrArg Subtype.val h⟩
end GlobalTheory.CxCoh.TowerOne
