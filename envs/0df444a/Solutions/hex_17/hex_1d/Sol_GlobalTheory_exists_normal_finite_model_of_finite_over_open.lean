-- Prove2me | solution 1 for GlobalTheory.exists_normal_finite_model_of_finite_over_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:22:12.628397+00:00
-- url     : https://prove2.me/submissions/fa1ea669-8bab-467a-a933-9448e2836159

import Mathlib
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_c1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNormalFiniteModelOfFiniteOverOpen
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_2f.hex_94.Thm_GlobalTheory_flat_fromNormalization_comp
import Theorems.hex_36.hex_94.Thm_GlobalTheory_isPreimmersion_of_isPullback_localization
import Theorems.hex_dc.hex_b1.Thm_GlobalTheory_isProjOver_comp_of_isFinite
import Theorems.hex_9d.hex_61.Thm_GlobalTheory_isProjOver_iff_isProper_and_exists_isAmpleLB
import Theorems.hex_76.hex_4c.Thm_GlobalTheory_isPullback_toNormalization_of_isLocalization
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (O F : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Field F] [Algebra O F] [IsFractionRing O F] (X U : Scheme.{0}) (s : X ⟶ Sp O) (c : U ⟶ Sp F) (f : U ⟶ X) (W : (pullback s (spMap (algebraMap O F))).Opens) (fW : U ⟶ W.toScheme), IsProjOver s → Geo.Tor.IsNormalScheme U → IsFinite fW → fW ≫ W.ι ≫ pullback.fst _ _ = f → fW ≫ W.ι ≫ pullback.snd _ _ = c → ∃ (Y : Scheme.{0}) (π : Y ⟶ X) (jQ : U ⟶ pullback (π ≫ s) (spMap (algebraMap O F))), IsFinite π ∧ Geo.Tor.IsNormalScheme Y ∧ IsProjOver (π ≫ s) ∧ Flat (π ≫ s) ∧ jQ ≫ pullback.snd _ _ = c ∧ jQ ≫ pullback.fst _ _ ≫ π = f ∧ IsOpenImmersion jQ ∧ Dense (Set.range jQ) ∧ ∀ y : ↥(pullback (π ≫ s) (spMap (algebraMap O F))), y ∈ Set.range jQ ↔ π (pullback.fst (π ≫ s) (spMap (algebraMap O F)) y) ∈ Set.range (W.ι ≫ pullback.fst s (spMap (algebraMap O F))) := by
  intro O F _ _ _ _ _ _ X U s c f W fW hs hU hfW hf hc
  have hprop : IsProper s := (isProjOver_iff_isProper_and_exists_isAmpleLB s).mp hs |>.1
  have hN : GlobalTheory.IsNormalScheme U := .of_pred hU
  have hb : IsPullback (pullback.fst s (spMap (algebraMap O F))) (pullback.snd _ _) s
      (spMap (algebraMap O F)) := .of_hasPullback _ _
  have : IsLocallyNoetherian (pullback s (spMap (algebraMap O F))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd s (spMap (algebraMap O F)))
  have : QuasiCompact f := by rw [← hf]; infer_instance
  have : QuasiSeparated f := by rw [← hf]; infer_instance
  have : LocallyOfFiniteType c := by rw [← hc]; infer_instance
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian c
  have w : f ≫ s = c ≫ spMap (algebraMap O F) := by
    rw [← hf, ← hc]; simp only [Category.assoc, pullback.condition]
  have hfin : IsFinite f.fromNormalization :=
    isFinite_fromNormalization_of_over_fractionRing (o := .of O) f s F c w
  have h := isPullback_toNormalization_of_isLocalization (nonZeroDivisors O) hb fW W.ι f hf.symm
  have hb' : IsPullback (pullback.fst (f.fromNormalization ≫ s) (spMap (algebraMap O F)))
      (pullback.snd _ _) (f.fromNormalization ≫ s) (spMap (algebraMap O F)) := .of_hasPullback _ _
  have hpre := isPreimmersion_of_isPullback_localization (nonZeroDivisors O) hb
  have hpre' := isPreimmersion_of_isPullback_localization (nonZeroDivisors O) hb'
  let q : pullback (f.fromNormalization ≫ s) (spMap (algebraMap O F)) ⟶
      pullback s (spMap (algebraMap O F)) :=
    pullback.lift (pullback.fst _ _ ≫ f.fromNormalization) (pullback.snd _ _)
      (by simpa using pullback.condition)
  have hq₁ : q ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.fromNormalization := pullback.lift_fst ..
  have hq₂ : q ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd ..
  have hq : IsPullback (pullback.fst (f.fromNormalization ≫ s) (spMap (algebraMap O F))) q
      f.fromNormalization (pullback.fst s (spMap (algebraMap O F))) :=
    IsPullback.of_bot (by rw [hq₂]; exact hb') hq₁.symm hb
  let j : U ⟶ pullback (f.fromNormalization ≫ s) (spMap (algebraMap O F)) :=
    pullback.lift f.toNormalization c (by simpa using w)
  have hj₁ : j ≫ pullback.fst _ _ = f.toNormalization := pullback.lift_fst ..
  have hj₂ : j ≫ pullback.snd _ _ = c := pullback.lift_snd ..
  have hjq : j ≫ q = fW ≫ W.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, hq₁, reassoc_of% hj₁, Category.assoc, hf]
      simp
    · rw [Category.assoc, hq₂, hj₂, Category.assoc, hc]
  have hj : IsPullback j fW q W.ι := IsPullback.of_right (by rw [hj₁]; exact h) hjq hq
  refine ⟨f.normalization, f.fromNormalization, j, hfin, IsNormalScheme.pred _,
    isProjOver_comp_of_isFinite _ hs, flat_fromNormalization_comp f F s c w, hj₂,
    by rw [reassoc_of% hj₁]; simp,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj.flip inferInstance, ?_, fun y ↦ ?_⟩
  · rw [hpre'.isEmbedding.isInducing.dense_iff]
    intro y
    have hd : DenseRange f.toNormalization := f.toNormalization.denseRange
    rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hj₁]
    exact hd _
  · rw [← Scheme.Hom.comp_apply, ← hq₁, Scheme.Hom.comp_apply]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨fW u, by rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply fW, ← hjq]; simp⟩
    · rintro ⟨v, hv⟩
      rw [Scheme.Hom.comp_apply] at hv
      obtain ⟨u, hu, -⟩ := Scheme.exists_preimage_of_isPullback hj y v
        (hpre.isEmbedding.injective hv).symm
      exact ⟨u, hu⟩
end GlobalTheory
