-- Prove2me | solution 1 for GlobalTheory.CxCoh.QAtFormal.qAt_formal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:42:17.674231+00:00
-- url     : https://prove2.me/submissions/bc842b9c-117f-4c68-9d5f-356561024677

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalProperties
import Theorems.hex_b4.hex_40.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_comp
import Theorems.hex_ef.hex_a0.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_of_comp_retract
import Theorems.hex_2d.hex_8a.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_of_isIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.QAtFormal
universe u
variable {C : Type u} [Category.{0} C] (K : Cx C)
namespace GlobalTheory.CxCoh.QAtFormal
theorem _root_.solution : ∀ (C : Type 1) [Category.{0} C] (K : Cx C),
    (∀ (T T' : C) (a : T ⟶ T') [IsIso a], K.QAt a) ∧
    (∀ (T T' T'' : C) (a : T ⟶ T') (b : T' ⟶ T''), K.QAt a → K.QAt b → K.QAt (a ≫ b)) ∧
    ∀ (T T' T'' : C) (a : T ⟶ T') (b : T' ⟶ T'') (c : T'' ⟶ T'), b ≫ c = 𝟙 T' → K.QAt (a ≫ b) → K.QAt a :=
  fun _ _ K => ⟨fun _ _ a _ => qAt_of_isIso K a, fun _ _ _ a b => qAt_comp K a b,
    fun _ _ _ a b c => qAt_of_comp_retract K a b c⟩
end GlobalTheory.CxCoh.QAtFormal
