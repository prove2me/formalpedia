-- Prove2me | solution 1 for GlobalTheory.Et.Small.good_forget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:30.906978+00:00
-- url     : https://prove2.me/submissions/da9c07db-fa57-475b-90de-d12e7cb999a6

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
namespace GlobalTheory.Et.Small
theorem _root_.solution {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (S : Type 1) [CommRing S]
    [Module.Flat ℤ S] [HasSheafify J (ModuleCat.{1} S)] : Good (sheafCompose J (forget₂ (ModuleCat.{1} S) Ab.{1})) := by
  let e : ℤ ≃+* ULift.{1} ℤ := ULift.ringEquiv.symm
  let f : ULift.{1} ℤ →+* S := (Int.castRingHom S).comp e.symm.toRingHom
  have hf : f.Flat := RingHom.Flat.comp (RingHom.Flat.of_bijective e.symm.bijective)
    ((RingHom.flat_algebraMap_iff (R := ℤ) (S := S)).2 inferInstance)
  let V : ModuleCat.{1} (ULift.{1} ℤ) ⥤ Ab.{1} := ModuleCat.restrictScalars e.toRingHom ⋙ forget₂ (ModuleCat.{1} ℤ) Ab.{1}
  have : V.IsEquivalence := Functor.isEquivalence_trans _ _
  let i : ModuleCat.restrictScalars.{1} f ⋙ V ≅ forget₂ (ModuleCat.{1} S) Ab.{1} := Iso.refl _
  have adj : V.asEquivalence.inverse ⋙ ModuleCat.extendScalars.{1, 1, 1} f ⊣ forget₂ (ModuleCat.{1} S) Ab.{1} :=
    (V.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} f)).ofNatIsoRight i
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : (forget₂ (ModuleCat.{1} S) Ab.{1}).IsLeftAdjoint :=
    (((ModuleCat.restrictCoextendScalarsAdj.{1, 1, 1} f).comp V.asEquivalence.toAdjunction).ofNatIsoLeft i).isLeftAdjoint
  have adj' := Sheaf.adjunction J adj
  have := adj'.isRightAdjoint
  have : PreservesFiniteLimits (V.asEquivalence.inverse ⋙ ModuleCat.extendScalars.{1, 1, 1} f) :=
    comp_preservesFiniteLimits _ _
  have : (Sheaf.composeAndSheafify J
      (V.asEquivalence.inverse ⋙ ModuleCat.extendScalars.{1, 1, 1} f)).PreservesMonomorphisms := by
    generalize V.asEquivalence.inverse ⋙ ModuleCat.extendScalars.{1, 1, 1} f = G at this
    have : PreservesLimitsOfShape WalkingCospan ((Functor.whiskeringRight Cᵒᵖ _ _).obj G) := inferInstance
    have : ((Functor.whiskeringRight Cᵒᵖ _ _).obj G).PreservesMonomorphisms := inferInstance
    infer_instance
  let j : sheafCompose J (forget₂ (ModuleCat.{1} S) Ab.{1}) ≅
      Sheaf.composeAndSheafify J (forget₂ (ModuleCat.{1} S) Ab.{1}) :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (sheafificationNatIso J Ab.{1})
  exact ⟨inferInstance, preservesFiniteColimits_of_natIso j.symm,
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj'⟩
end GlobalTheory.Et.Small
