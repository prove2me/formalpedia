-- Prove2me | solution 1 for GlobalTheory.SepCech.cechAug_sepClosure_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:11:09.352759+00:00
-- url     : https://prove2.me/submissions/5d2e2ffa-ffb1-4887-9581-7c45262749ee

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_29.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomologyStatement
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCohomologyContinuousOnConeOfLevelwiseStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitFiniteSubextensionRingCoconeStatement
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitFiniteSubextensionSpecArrowConeStatement
import Definitions.hex_b5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelPreservesCofilteredLimitStatement
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityCofilteredLimitRepresentedAffineStatement
import Definitions.hex_4a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapSmoothSurjectiveOfIsSeparableStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationSepClosureIsEquivalence
import Theorems.hex_6d.hex_5f.Thm_GlobalTheory_SepCech_aug_comm
import Theorems.hex_21.hex_8a.Thm_GlobalTheory_SepCech_cont
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_EtC_ResBasic_aug_comm
import Theorems.hex_94.hex_ed.Thm_GlobalTheory_T_etC_a2
import Theorems.hex_03.hex_c5.Thm_GlobalTheory_T_smooth_and_surjective_spec_map_of_isSeparable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.SepCech
namespace GlobalTheory.SepCech
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω], Eqv R (cechAug (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) F := by
  intro R _ F hF K Ω _ _ _ _
  haveI : Algebra.IsSeparable K Ω := IsSepClosure.separable
  have hc := cont R F hF K Ω
  have hA : ∀ L : (FinSub K Ω)ᵒᵖ, Eqv R (cechAug (Spec.map (CommRingCat.ofHom (algebraMap K L.unop.1)))) F := by
    intro L
    haveI := L.unop.2
    haveI : Algebra.IsSeparable K L.unop.1 := Algebra.isSeparable_tower_bot_of_isSeparable K L.unop.1 Ω
    obtain ⟨h1, h2⟩ := GlobalTheory.T.smooth_and_surjective_spec_map_of_isSeparable K L.unop.1
    exact GlobalTheory.T.etC_a2 R _ F
  have hw : ∀ L : (FinSub K Ω)ᵒᵖ, (cechCone K Ω).π.app L ≫ cechAug (Spec.map (CommRingCat.ofHom (algebraMap K L.unop.1))) =
      cechAug (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := fun L => aug_comm _ _ _ _
  have hw2 : ∀ ⦃L L' : (FinSub K Ω)ᵒᵖ⦄ (f : L ⟶ L'), (arr K Ω ⋙ SimplicialObject.cechNerve).map f ≫
      cechAug (Spec.map (CommRingCat.ofHom (algebraMap K L'.unop.1))) =
      cechAug (Spec.map (CommRingCat.ofHom (algebraMap K L.unop.1))) := fun L L' f => aug_comm _ _ _ _
  intro n
  constructor
  · refine (injective_iff_map_eq_zero (pull R _ F n)).mpr (fun z hz => ?_)
    let L0 : (FinSub K Ω)ᵒᵖ := op ⟨⊥, inferInstance⟩
    have h0 : pull R ((cechCone K Ω).π.app L0) F n
        (pull R (cechAug (Spec.map (CommRingCat.ofHom (algebraMap K L0.unop.1)))) F n z) = 0 :=
      (pull_comp R _ _ F n z).symm.trans ((congrArg (fun g => pull R g F n z) (hw L0)).trans hz)
    obtain ⟨L1, f, hf⟩ := (hc n).2 L0 _ h0
    have hf' : pull R (cechAug (Spec.map (CommRingCat.ofHom (algebraMap K L1.unop.1)))) F n z = 0 :=
      (congrArg (fun g => pull R g F n z) (hw2 f)).symm.trans
        ((pull_comp R ((arr K Ω ⋙ SimplicialObject.cechNerve).map f)
          (cechAug (Spec.map (CommRingCat.ofHom (algebraMap K L0.unop.1)))) F n z).trans hf)
    exact ((injective_iff_map_eq_zero (pull R _ F n)).mp (hA L1 n).1) z hf'
  · intro x
    obtain ⟨L, y, hy⟩ := (hc n).1 x
    obtain ⟨z, rfl⟩ := (hA L n).2 y
    refine ⟨z, ?_⟩
    rw [← hy]
    exact (congrArg (fun g => pull R g F n z) (hw L)).symm.trans (pull_comp R _ _ F n z)
end GlobalTheory.SepCech
