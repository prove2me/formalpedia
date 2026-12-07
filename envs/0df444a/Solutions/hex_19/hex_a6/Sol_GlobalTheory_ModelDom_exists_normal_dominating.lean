-- Prove2me | solution 1 for GlobalTheory.ModelDom.exists_normal_dominating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:48:19.845491+00:00
-- url     : https://prove2.me/submissions/5628eab9-11ff-4a44-8f14-a9adbbbb5293

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Theorems.hex_ec.hex_75.Thm_GlobalTheory_ModelDom_dim_le_of_birational
import Theorems.hex_a6.hex_6e.Thm_GlobalTheory_ModelDom_exists_isIso_restrict
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_4d.hex_d8.Thm_GlobalTheory_IsNormalScheme_normalization_of_isIntegral
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_pullback
import Theorems.hex_01.hex_0f.Thm_GlobalTheory_ProjVar_Var_isNormalScheme
import Theorems.hex_01.hex_76.Thm_GlobalTheory_ZH_RatModel_IsNm_isNormalScheme
import Theorems.hex_6e.hex_6e.Thm_GlobalTheory_birational_of_isIso_morphismRestrict
import Theorems.hex_2f.hex_94.Thm_GlobalTheory_flat_fromNormalization_comp
import Theorems.hex_47.hex_1d.Thm_GlobalTheory_isProjOver_comp_of_finite
import Theorems.hex_76.hex_4c.Thm_GlobalTheory_isPullback_toNormalization_of_isLocalization
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ModelDom
namespace GlobalTheory.ModelDom
theorem _root_.solution (F : Type) [Field F] [NumberField F] (Y : Var F) (M M' : TrueGeo.Model Y) :
    ∃ (N : TrueGeo.Model Y) (π : N.X ⟶ M.X) (π' : N.X ⟶ M'.X), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme N.X ∧
      π ≫ M.p = N.p ∧ π' ≫ M'.p = N.p ∧ N.j ≫ π = M.j ∧ N.j ≫ π' = M'.j ∧
      (∃ U : M.X.Opens, (U : Set M.X).Nonempty ∧ IsIso (π ∣_ U)) ∧
      ∃ U : M'.X.Opens, (U : Set M'.X).Nonempty ∧ IsIso (π' ∣_ U) := by
  have H₀ := M.pb
  have := M.ar.isIntegral
  have := M'.ar.isIntegral
  have := M.ar.isLocallyNoetherian
  have : IsProper M.p := CommonModel.isProper_of_isProjOver M.ar.isProjOver
  have : IsProper M'.p := CommonModel.isProper_of_isProjOver M'.ar.isProjOver
  let r := pullback.fst M.p M'.p
  let h : Y.X ⟶ pullback M.p M'.p := pullback.lift M.j M'.j (M.pb.w.trans M'.pb.w.symm)
  have hr : h ≫ r = M.j := pullback.lift_fst _ _ _
  have hr' : h ≫ pullback.snd M.p M'.p = M'.j := pullback.lift_snd _ _ _
  have hW : IsProjOver (r ≫ M.p) := GlobalTheory.ProjSpace.isProjOver_pullback M.ar.isProjOver M'.ar.isProjOver
  have w : h ≫ r ≫ M.p = Y.str ≫ spMap (algebraMap (𝓞 F) F) := by rw [← Category.assoc, hr, H₀.w]
  have hb := IsPullback.of_hasPullback (r ≫ M.p) (spMap (algebraMap (𝓞 F) F))
  let f' : Y.X ⟶ pullback (r ≫ M.p) (spMap (algebraMap (𝓞 F) F)) := pullback.lift h Y.str w
  let ρ : pullback (r ≫ M.p) (spMap (algebraMap (𝓞 F) F)) ⟶ Y.X :=
    H₀.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _) (by rw [Category.assoc]; exact hb.w)
  have hρ : ρ ≫ Y.str = pullback.snd _ _ := H₀.lift_snd _ _ _
  have hfρ : f' ≫ ρ = 𝟙 Y.X := by
    apply H₀.hom_ext
    · rw [Category.assoc, H₀.lift_fst, pullback.lift_fst_assoc, hr, Category.id_comp]
    · rw [Category.assoc, hρ, pullback.lift_snd, Category.id_comp]
  have : IsSeparated (ρ ≫ Y.str) := by rw [hρ]; infer_instance
  have : IsSeparated ρ := IsSeparated.of_comp ρ Y.str
  have : IsClosedImmersion (f' ≫ ρ) := by rw [hfρ]; infer_instance
  have : IsClosedImmersion f' := IsClosedImmersion.of_comp f' ρ
  have hh : h = f' ≫ 𝟙 _ ≫ pullback.fst _ _ := by rw [Category.id_comp, pullback.lift_fst]
  have : IsAffineHom (pullback.fst (r ≫ M.p) (spMap (algebraMap (𝓞 F) F))) :=
    MorphismProperty.of_isPullback hb.flip (isAffineHom_of_isAffine _)
  have : IsAffineHom h := by rw [hh]; infer_instance
  have hpb := GlobalTheory.isPullback_toNormalization_of_isLocalization (nonZeroDivisors (𝓞 F)) hb f' (𝟙 _) h hh
  rw [Category.id_comp] at hpb
  have hfin : IsFinite h.fromNormalization :=
    GlobalTheory.isFinite_fromNormalization_of_over_fractionRing (o := .of (𝓞 F)) h (r ≫ M.p) F Y.str w
  have : GlobalTheory.IsNormalScheme Y.X := Y.isNormalScheme
  have : GlobalTheory.IsNormalScheme h.normalization := GlobalTheory.IsNormalScheme.normalization_of_isIntegral h
  have hint : IsIntegral h.normalization := inferInstance
  have : Flat (spMap (algebraMap (𝓞 F) F)) := flat_specMap_localization (nonZeroDivisors (𝓞 F)) F
  have : IsPreimmersion (spMap (algebraMap (𝓞 F) F)) :=
    IsPreimmersion.of_isLocalization (R := 𝓞 F) (S := F) (nonZeroDivisors (𝓞 F))
  have : Flat M.j := MorphismProperty.of_isPullback M.pb.flip ‹_›
  have : Flat M'.j := MorphismProperty.of_isPullback M'.pb.flip ‹_›
  have : IsPreimmersion M.j := MorphismProperty.of_isPullback M.pb.flip ‹_›
  have : IsPreimmersion M'.j := MorphismProperty.of_isPullback M'.pb.flip ‹_›
  have e₁ : h.toNormalization ≫ h.fromNormalization ≫ r = M.j := by
    rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hr]
  have e₂ : h.toNormalization ≫ h.fromNormalization ≫ pullback.snd M.p M'.p = M'.j := by
    rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hr']
  have hU := exists_isIso_restrict h.toNormalization (h.fromNormalization ≫ r) M.j e₁
  have hU' := exists_isIso_restrict h.toNormalization (h.fromNormalization ≫ pullback.snd M.p M'.p) M'.j e₂
  have hdim : topologicalKrullDim h.normalization = (Y.dim + 1 : ℕ) := by
    obtain ⟨U, hne, _⟩ := hU
    obtain ⟨_, _⟩ := birational_of_isIso_morphismRestrict (h.fromNormalization ≫ r) U hne.to_subtype
    have := surjective_of_isDominant_of_isClosed_range (h.fromNormalization ≫ r)
      (h.fromNormalization ≫ r).isClosedMap.isClosed_range
    rw [← M.ar.dim_eq]
    exact (dim_le_of_birational (h.fromNormalization ≫ r)).antisymm
      (PosBaseChange.dim_le_of_isClosedMap (h.fromNormalization ≫ r).isClosedMap
        (h.fromNormalization ≫ r).surjective)
  have hfl : Flat (h.fromNormalization ≫ r ≫ M.p) := GlobalTheory.flat_fromNormalization_comp h F (r ≫ M.p) Y.str w
  have hfZ : Flat (spMap (Int.castRingHom (𝓞 F))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℤ (𝓞 F))
  have hpb' := hpb.paste_vert hb
  rw [pullback.lift_snd] at hpb'
  refine ⟨⟨h.normalization, h.fromNormalization ≫ r ≫ M.p,
    ⟨M.ar.isDomain, M.ar.finite, hint, GlobalTheory.isProjOver_comp_of_finite _ _ _ _ _ hfin hW, inferInstance, hdim⟩,
    h.toNormalization, hpb'⟩, h.fromNormalization ≫ r, h.fromNormalization ≫ pullback.snd M.p M'.p,
    GlobalTheory.IsNormalScheme.pred _, Category.assoc _ _ _, ?_, e₁, e₂, hU, hU'⟩
  change (h.fromNormalization ≫ pullback.snd M.p M'.p) ≫ M'.p = h.fromNormalization ≫ r ≫ M.p
  rw [Category.assoc, ← pullback.condition]
end GlobalTheory.ModelDom
