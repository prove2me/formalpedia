-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.pair_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:01:49.590129+00:00
-- url     : https://prove2.me/submissions/be441b58-1966-438f-a6a9-48d22a395b60

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_03.hex_5a.Thm_PositivityTheory_Xgn_JetKernelRank_pair_mul
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_dc.hex_44.Thm_GlobalTheory_AbelianQuotient_flat_tensorHom
import Theorems.hex_a9.hex_79.Thm_GlobalTheory_AbelianQuotient_quasiCompact_tensorHom
import Theorems.hex_2e.hex_6c.Thm_GlobalTheory_AbelianQuotient_surjective_tensorHom
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_f0.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FlatOnModel_exists_gen
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_CubeDescent_exists_gen_descend
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
noncomputable section
open ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] (hA : IsAbelianScheme G) {L : LB G.left}
  (hL : L.IsLB) {f g : G ⟶ G} [IsMonHom f] [IsMonHom g] {K : Type} [Fintype K]
  {φ : K → ((G ⊗ G).left ⟶ G.left)} {ε : K → ℤ} {w : LB.Gen (LB.LinComb L φ ε)} (hw : w.IsGen) (hW : AdSum f g φ ε)
include hA hL hw hW
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution [Flat f.left] [Surjective f.left] [QuasiCompact f.left] (hK : Out.KTriv G L)
    {R : Type} [CommRing R] [IsLocalRing R] (s : Sp R ⟶ S) (v : Over.mk s ⟶ G) (hv : v ≫ g = 1)
    (h : ∀ (T : Over S) (ρ : T ⟶ Over.mk s) (x : T ⟶ G), x ≫ f = 1 → ∀ z J, Good L z J →
      val₂ w z J x (ρ ≫ v) = val₂ w z J 1 (ρ ≫ v)) : v = 1 := by
  let T : Over S := Over.mk s
  let π : T ⊗ G ⟶ T ⊗ G := 𝟙 T ⊗ₘ f
  have : IsIso (𝟙 T : T ⟶ T).left := inferInstanceAs (IsIso (𝟙 T.left))
  have : Flat π.left := GlobalTheory.AbelianQuotient.flat_tensorHom _ _
  have : Surjective π.left := GlobalTheory.AbelianQuotient.surjective_tensorHom _ _
  have : QuasiCompact π.left := GlobalTheory.AbelianQuotient.quasiCompact_tensorHom _ _
  have p₁ : π ≫ fst T G = fst T G := by simp [π]
  have p₂ : π ≫ snd T G = snd T G ≫ f := by simp [π]
  let ψ : Fin 4 → ((T ⊗ G).left ⟶ G.left) :=
    ![(snd T G * (fst T G ≫ v)).left, (snd T G).left, (fst T G ≫ v).left, (1 : T ⊗ G ⟶ G).left]
  obtain ⟨σ, hσ, vσ⟩ := exists_gen hL (φ' := fun k => π.left ≫ ψ k) (ε' := ![1, -1, -1, 1]) (fun U _ h => by
      refine (prod_neg _ _ (hW (snd T G) (fst T G ≫ v) U h)).trans ?_
      rw [Fin.prod_univ_four]
      show _ = h (π ≫ (snd T G * (fst T G ≫ v))).left ^ (1 : ℤ) * h (π ≫ snd T G).left ^ (-1 : ℤ) *
        h (π ≫ fst T G ≫ v).left ^ (-1 : ℤ) * h (π ≫ (1 : T ⊗ G ⟶ G)).left ^ (1 : ℤ)
      rw [MonObj.comp_mul, MonObj.comp_one, ← Category.assoc π, p₁, p₂, Category.assoc, hv, MonObj.comp_one,
        _root_.mul_one]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
      module)
    (LB.invGen L _ _ (LB.pullGen L _ _ w (lift (snd T G) (fst T G ≫ v)).left))
    (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hw _))
  obtain ⟨u, hu⟩ := GlobalTheory.CubeDescent.exists_gen_descend hL π.left ψ _ σ hσ fun Z g₁ g₂ z J hJ e => by
    let T' : Over S := Over.mk (g₂ ≫ (T ⊗ G).hom)
    let k₂ : T' ⟶ T ⊗ G := Over.homMk g₂ rfl
    let k₁ : T' ⟶ T ⊗ G := Over.homMk g₁ (by
      change g₁ ≫ (T ⊗ G).hom = g₂ ≫ (T ⊗ G).hom
      rw [← Over.w π, reassoc_of% e])
    have e' : k₁ ≫ π = k₂ ≫ π := Over.OverMorphism.ext e
    have e₁ : k₁ ≫ fst T G = k₂ ≫ fst T G := by simpa only [Category.assoc, p₁] using e' =≫ fst _ _
    have e₂ : (k₁ ≫ snd T G) ≫ f = (k₂ ≫ snd T G) ≫ f := by simpa only [Category.assoc, p₂] using e' =≫ snd _ _
    rw [vσ _ _ z J hJ, vσ _ _ z J hJ, val_inv, val_inv]
    refine congrArg (·⁻¹) ((val_ros w k₁ hJ _ _).trans (Eq.trans ?_ (val_ros w k₂ hJ _ _).symm))
    have hx : ((k₂ ≫ snd T G)⁻¹ * (k₁ ≫ snd T G)) ≫ f = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, e₂, inv_mul_cancel]
    have a := pair_mul hA hL hw hW _ (k₂ ≫ snd T G) ((k₂ ≫ fst T G) ≫ v) hx
      (by rw [Category.assoc, hv, MonObj.comp_one]) hJ
    rw [mul_inv_cancel_left, h T' _ _ hx z J hJ] at a
    rw [← Category.assoc, ← Category.assoc, e₁]
    exact mul_right_cancel a
  obtain ⟨c, hc⟩ := DVR.exists_gen_of_local (V := R) L hL (![v.left, (1 : T ⟶ G).left] : Fin 2 → _) ![1, -1]
  have s₀ : ψ 0 = (lift (fst T G ≫ v) (snd T G) ≫ μ[G]).left := by
    show (snd T G * (fst T G ≫ v)).left = ((fst T G ≫ v) * snd T G).left
    rw [mul_comm]
  have s₃ : ψ 3 = (fst T G).left ≫ (1 : T ⟶ G).left :=
    congrArg (fun q : T ⊗ G ⟶ G => q.left) (MonObj.comp_one (fst T G)).symm
  obtain ⟨w', hw', -⟩ := exists_gen hL
    (φ' := (![(lift (fst T G ≫ v) (snd T G) ≫ μ[G]).left, (snd T G).left] : Fin 2 → _)) (ε' := ![1, -1])
    (fun U _ h => by
      refine (Fintype.prod_sum_type _).trans ?_
      rw [Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two]
      show h (ψ 0) ^ (1 : ℤ) * h (snd T G).left ^ (-1 : ℤ) * h ((fst T G).left ≫ v.left) ^ (-1 : ℤ) *
        h (ψ 3) ^ (1 : ℤ) * (h ((fst T G).left ≫ v.left) ^ (1 : ℤ) *
        h ((fst T G).left ≫ (1 : T ⟶ G).left) ^ (-1 : ℤ)) =
        h (lift (fst T G ≫ v) (snd T G) ≫ μ[G]).left ^ (1 : ℤ) * h (snd T G).left ^ (-1 : ℤ)
      rw [s₀, s₃]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module)
    (LB.mulGen L _ _ _ _ u (LB.pullGen L _ _ c (fst T G).left))
    (mulGen_isGen _ _ _ _ _ _ _ hu (pullGen_isGen _ _ _ _ hc _))
  exact hK R s v fun _ => ⟨⊤, trivial, gen_chartPull (chartPullPull _ _ _ rfl) w' hw'⟩
end PositivityTheory.Xgn.JetKernelRank
