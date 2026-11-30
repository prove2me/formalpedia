-- Prove2me | solution 1 for GlobalTheory.CM.LieGlue.exists_cover_lieLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:39:43.356268+00:00
-- url     : https://prove2.me/submissions/9b65f600-56c4-40af-bba3-e49089fc5a2c

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Theorems.hex_a3.hex_8f.Thm_GlobalTheory_CM_LieGlue_exists_glue
import Theorems.hex_af.hex_5d.Thm_GlobalTheory_CM_LieGlue_isTangent_of_isVecOver
import Theorems.hex_79.hex_12.Thm_GlobalTheory_CM_LieGlue_exists_matrix
import Theorems.hex_d1.hex_3c.Thm_GlobalTheory_CM_LieGlue_isVecOver_iff
import Theorems.hex_d7.hex_8f.Thm_GlobalTheory_CM_LieGlue_exists_comb_iff
import Theorems.hex_4f.hex_25.Thm_GlobalTheory_CM_LieGlue_exists_finite_cover
import Theorems.hex_2b.hex_94.Thm_GlobalTheory_CM_LieGlue_exists_lift
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_CM_EllComp_isVecOver_cancel
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_1b.hex_70.Thm_GlobalTheory_LieLoc_lie_locally_free
import Theorems.hex_06.hex_86.Thm_GlobalTheory_PolPull_isCommMonObj_of_isGrpPullback
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue
namespace GlobalTheory.CM.LieGlue
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (P : Out.PolAV (Sp (𝓞 K))) (F : GenFib P), ∃ (n : ℕ) (r : Fin n → 𝓞 K) (M : Fin n → Matrix (Fin F.P₀.g) (Fin F.P₀.g) K), Ideal.span (Set.range r) = ⊤ ∧ (∀ i, r i ≠ 0 ∧ (M i).det ≠ 0) ∧ (∀ c, c ∈ F.lieLat ↔ ∀ i, ∃ (k : ℕ) (a : Fin F.P₀.g → 𝓞 K), r i ^ k • c = ∑ j, a j • M i j) ∧
  ∀ i (R : Type) [CommRing R] [Algebra (𝓞 K) R] [Algebra R K] [IsScalarTower (𝓞 K) R K] (G : Over (Sp R)) [GrpObj G] (φ : G.left ⟶ P.A.left) (ψ : F.P₀.A.left ⟶ G.left), IsUnit (algebraMap (𝓞 K) R (r i)) → IsGrpPullback G P.A (spMap (algebraMap (𝓞 K) R)) φ → IsGrpPullback F.P₀.A G (spMap (algebraMap R K)) ψ → ψ ≫ φ = F.φ → ∃ e : Fin F.P₀.g → (epsR R ⟶ G), IsLieBasis e ∧ ∀ j, ∃ w, IsVecOver (algebraMap R K) ψ (e j) w ∧ IsLieComb (M i j) F.v w := by
  intro K _ _ P F
  have := P.isAb.comm
  have := P.isAb.proper
  have := P.isAb.smooth
  have := F.P₀.isAb.comm
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective _ _
  obtain ⟨n, r, hr, hQ⟩ := exists_finite_cover _
    (LieLoc.lie_locally_free (𝓞 K) P.A F.P₀.g (F.fib.1 ▸ P.smoothDim))
  choose hr0 e he using hQ
  have hu : ∀ i, IsUnit (algebraMap (𝓞 K) K (r i)) := fun i => ((map_ne_zero_iff _ hinj).2 (hr0 i)).isUnit
  let g : ∀ i, Localization.Away (r i) →+* K := fun i => IsLocalization.Away.lift (r i) (hu i)
  have hg : ∀ i, (g i).comp (algebraMap (𝓞 K) _) = algebraMap (𝓞 K) K := fun i => IsLocalization.Away.lift_comp _ _
  have hφ := fun i => isGrpPullback_pullback P.A (spMap (algebraMap (𝓞 K) (Localization.Away (r i))))
  have hcomm := fun i => PolPull.isCommMonObj_of_isGrpPullback (hφ i)
  have hsm := fun i => MorphismProperty.of_isPullback (P := @Smooth) (hφ i).1 P.isAb.smooth
  choose ψ hψφ hψ using fun i => exists_lift (hg i) (hφ i) F.fib.2.1
  choose M hdet hM using fun i => exists_matrix (hψ i) (hsm i) (he i) F.basis
  have alg := LieComb.lieComb_algebra K F.P₀.A _ F.v F.basis.1
  refine ⟨n, r, M, hr, fun i => ⟨hr0 i, hdet i⟩, fun c => ?_, ?_⟩
  · simp only [← fun i => exists_comb_iff (r i) (g i) (hg i) (M i) c]
    constructor
    · intro hc i
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨u, hu, w, hw, hc⟩ := hc
        obtain ⟨t, ht, -⟩ := existsUnique_isVecOver (f := algebraMap (𝓞 K) (Localization.Away (r i)))
          (A' := (Over.pullback (spMap (algebraMap (𝓞 K) (Localization.Away (r i))))).obj P.A) (hφ i).1 u
        obtain ⟨a, ha, -⟩ := (he i).2 t (ht.isTangent (hφ i) hu)
        have h := EllComp.isVecOver_cancel (hφ i).1 (hψ i).1 ht (by rw [hg, hψφ]; exact hw)
        exact ⟨a, (F.basis.2 w (alg.2.1 _ _ hc)).unique hc ((isVecOver_iff (hψ i) F.basis (hM i) ha w).1 h)⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, by simp [add_smul, Finset.sum_add_distrib]⟩
      | smul s x _ hx =>
        obtain ⟨a, rfl⟩ := hx
        refine ⟨fun j => algebraMap (𝓞 K) _ s * a j, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, mul_smul, ← RingHom.comp_apply, hg, algebraMap_smul]
    · intro hc
      choose a ha using hc
      obtain ⟨w, hw, -⟩ := alg.1 c
      choose t ht using fun i => ((LieComb.lieComb_algebra _ _ _ (e i) (he i).1).1 (a i)).exists
      have hwt : ∀ i, IsVecOver (g i) (ψ i) (t i) w := fun i =>
        (isVecOver_iff (hψ i) F.basis (hM i) (ht i) w).2 (ha i ▸ hw)
      obtain ⟨u, hu⟩ := exists_glue _ hinj r hr g hg (w.left ≫ F.φ) (fun i => (t i).left ≫ pullback.fst _ _)
        (fun i => by rw [Category.assoc, (hφ i).1.w, ← Category.assoc, Over.w])
        (fun i => by rw [← Category.assoc, ← hwt i, Category.assoc, hψφ])
      exact Submodule.subset_span
        ⟨u, isTangent_of_isVecOver hinj F.fib.2.1 hu.symm (alg.2.1 _ _ hw), w, hu.symm, hw⟩
  · intro i R _ _ _ _ G _ φ ψ' hri h₁ h₂ h₃
    let l : Localization.Away (r i) →+* R := IsLocalization.Away.lift (r i) hri
    have hl : l.comp (algebraMap (𝓞 K) _) = algebraMap (𝓞 K) R := IsLocalization.Away.lift_comp _ _
    have hgl : (algebraMap R K).comp l = g i := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (r i)) ?_
      rw [RingHom.comp_assoc, hl, hg, ← IsScalarTower.algebraMap_eq]
    obtain ⟨χ, hχφ, hχ⟩ := exists_lift hl (hφ i) h₁
    have := PolPull.isCommMonObj_of_isGrpPullback h₁
    obtain ⟨e', he', hee⟩ := exists_isLieBasis_baseChange _ R l _ G χ hχ (hsm i) _ (e i) (he i)
    have hψχ : ψ' ≫ χ = ψ i := by
      refine (hφ i).1.hom_ext ?_ ?_
      · rw [Category.assoc, hχφ, h₃, hψφ]
      · rw [Category.assoc, hχ.1.w, ← Category.assoc, h₂.1.w, Category.assoc, spMap_comp_spMap, hgl, (hψ i).1.w]
    refine ⟨e', he', fun j => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hM i j
    exact ⟨w, EllComp.isVecOver_cancel hχ.1 h₂.1 (hee j) (by rw [hgl, hψχ]; exact hw), hw'⟩
end GlobalTheory.CM.LieGlue
