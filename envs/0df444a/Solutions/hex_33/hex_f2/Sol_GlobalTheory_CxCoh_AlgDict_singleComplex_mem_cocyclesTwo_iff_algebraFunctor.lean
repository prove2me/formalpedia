-- Prove2me | solution 1 for GlobalTheory.CxCoh.AlgDict.singleComplex_mem_cocyclesTwo_iff_algebraFunctor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:38:43.733767+00:00
-- url     : https://prove2.me/submissions/2bf065ed-c170-4c1a-9dec-c6b34ce98b30

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_70.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh GlobalTheory.CatCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.AlgDict
universe u
variable {R : Type} [CommRing R] {C : Type u} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CxCoh.AlgDict
theorem _root_.solution (c : (Cx.single (Coef.ofAlg F)).T2) :
    c ∈ (Cx.single (Coef.ofAlg F)).Z2 ↔ c.1 ∈ Z2 F :=
  ⟨fun h _ _ _ _ φ ψ χ ↦ h.1 _ _ _ _ φ ψ χ,
    fun h ↦ ⟨fun _ _ _ _ φ ψ χ ↦ h φ ψ χ, fun _ _ _ _ _ ↦ Subsingleton.elim _ _,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
end GlobalTheory.CxCoh.AlgDict
