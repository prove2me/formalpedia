-- Prove2me | solution 1 for GlobalTheory.UnifDescent.expBij_descends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:51.38148+00:00
-- url     : https://prove2.me/submissions/bf00d253-1fe6-480d-a1e7-3ecdcdccc6f0

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_42.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijOfOnto
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfExpBij
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfLaws
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_30.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationChartValueFormsCorrespondStatement
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBaseStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
import Theorems.hex_cc.hex_4c.Thm_GlobalTheory_UnifDescent_exists_restricts
import Theorems.hex_6d.hex_43.Thm_GlobalTheory_UnifDescent_fe_of_field
import Theorems.hex_55.hex_76.Thm_GlobalTheory_UnifDescent_fe_of_pull
import Theorems.hex_1a.hex_d5.Thm_GlobalTheory_UnifDescent_fe_of_expandsAt
import Theorems.hex_04.hex_7d.Thm_GlobalTheory_UnifDescent_exists_extends
import Theorems.hex_9a.hex_9a.Thm_GlobalTheory_UnifDescent_expBij_of_total
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_d4.hex_2f.Thm_GlobalTheory_FieldBaseChange_secScal_iff_val
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_d6.hex_90.Thm_GlobalTheory_ThetaBaseChange_exists_fraction_map
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_ThetaBaseChange_grp_generic
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_91.hex_83.Thm_GlobalTheory_UU_finrank_fam_of_laws
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_expandsAt_transport
import Theorems.hex_53.hex_d6.Thm_GlobalTheory_finrank_fam_of_expBij
import Theorems.hex_04.hex_59.Thm_P2M_GlobalTheory_ExpGTrans_fam_B_pull_88ae84d64707
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifDescent
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'}
  {φ : R →+* R'} {D : DegData R I} {D' : DegData R' I'}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {A' : PolAV (Spec (CommRingCat.of (FractionRing R')))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
namespace GlobalTheory.UnifDescent
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) (hR : AdmBase R I) (hR' : AdmBase R' I')
    (hφ : Function.Injective φ) (hD : IsPullDeg φ D.toPre D'.toPre) (hG : IsSemiAbelian G) (hG' : IsSemiAbelian G')
    (U : UnifPre I D A G) (U' : Unif I' D' A' G') {Ψ : G'.left ⟶ G.left} (gΨ : IsGrpPullback G' G (specOf φ) Ψ)
    (wL : LB.Iso U'.LG.L (U.LG.L.pull Ψ)) (hwL : wL.IsGen) (hlev : ∀ e, Level hD U U'.toUnifPre Ψ wL e)
    {k : ℕ} (hk : 1 ≤ k) (hint : ∀ σ : H0 U.LG.L k, ∃ f, ∀ e, U.ExpandsAt e k σ f) : U.ExpBij k := by
  have := hG.geomConnected
  have := hG'.geomConnected
  have inj : Function.Injective ((algebraMap R' (FractionRing R')).comp φ) :=
    (IsFractionRing.injective R' (FractionRing R')).comp hφ
  letI : Algebra (FractionRing R) (FractionRing R') := (IsFractionRing.lift (K := FractionRing R) inj).toAlgebra
  have hF : ∀ r : R, algebraMap (FractionRing R) (FractionRing R') (algebraMap R (FractionRing R) r) =
      algebraMap (FractionRing R') (FractionRing R') (algebraMap R' (FractionRing R') (φ r)) := fun r =>
    IsFractionRing.lift_algebraMap (K := FractionRing R) inj r
  obtain ⟨g, hg₁, hg₂⟩ := ThetaBaseChange.exists_fraction_map φ (FractionRing R') hF
  have hT : (jFK (R := R') (FractionRing R') ≫ jK R') ≫ specOf φ = jFK (R := R) (FractionRing R') ≫ jK R := by
    rw [Category.assoc, ← hg₁, ← Category.assoc, hg₂]
  have gA := ThetaBaseChange.grp_generic U
  have gA' := (ThetaBaseChange.grp_generic U'.toUnifPre).comp gΨ
  have hA : A'.g = A.g := by
    have sq : IsPullback (gA.1.lift _ (A'.A.hom ≫ g) (by rw [gA'.1.w, Category.assoc, hg₁])) A'.A.hom A.A.hom g :=
      IsPullback.of_right (by rw [gA.1.lift_fst, hg₁]; exact gA'.1) (gA.1.lift_snd _ _ _) gA.1
    exact H1.dim_unique _ A'.smoothDim
      ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback sq A.smoothDim)
      (eSec A'.A (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (FractionRing R')))
  have hB : D'.toPre.P.g = D.toPre.P.g := H1.dim_unique _ D'.toPre.P.smoothDim
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (pull_grp hD).1 D.toPre.P.smoothDim)
    (eSec D'.toPre.P.A (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R'))
  have hrk : D'.toPre.rank = D.toPre.rank := hD.xe.toIntLinearEquiv.finrank_eq
  obtain ⟨hfin, hd⟩ := finrank_fam_of_laws hL hL₂ R D.toPre D.tau_bimult (FractionRing R) k hk
  obtain ⟨-, hd'⟩ := finrank_fam_of_laws hL hL₂ R' D'.toPre D'.tau_bimult (FractionRing R') k hk
  have hdA := finrank_fam_of_expBij hL.secBaseChange R' I' hR' D' A' G' U'.toUnifPre k hk (U'.expand k hk)
  refine expBij_of_total hL.secBaseChange hR U hk hfin (by rw [hd, ← hrk, ← hB, ← hd', hdA, hA]) fun s => ?_
  obtain ⟨r, hr, σ, hσ⟩ := exists_extends hG U k s
  obtain ⟨f, hf⟩ := hint σ
  obtain ⟨σ', hσ', -⟩ := SecPull.existsUnique_secPull _ _ _ _ U.LG.L U'.LG.L _ U.LG.isLB U'.LG.isLB wL hwL
    (Fin 1) (fun _ => 𝟙 G'.left) (fun _ => 𝟙 G.left) (fun _ => (k : ℤ)) Ψ
    (fun _ => by rw [Category.id_comp, Category.comp_id]) σ
  choose f' hf' using fun x => (SecPull.existsUnique_secPull _ _ _ _ _ _ _ D.toPre.P.isLB D'.toPre.P.isLB hD.w
    hD.w_gen (Fin 4) (D'.toPre.famφB x) (D.toPre.famφB (hD.xe x)) (DegPre.famε k) _ (ExpGTrans.famφB_pull hD x)
    (f (hD.xe x))).exists
  have hE' : ∀ e, U'.ExpandsAt e k σ' f' := fun e => by
    obtain ⟨h, hh⟩ := hlev e
    exact expandsAt_transport R R' I I' D D' A A' G G' U U'.toUnifPre _ hD.w hD.xe _ wL hD.w_gen hwL
      (ExpGTrans.famφB_pull hD) e e k h hh σ σ' f f' hσ' hf' (hf e)
  obtain ⟨t', ht'⟩ := exists_restricts (FractionRing R') f'
  obtain ⟨t₁, ht₁⟩ := exists_restricts (FractionRing R') f
  obtain ⟨t, ht⟩ := exists_restricts (FractionRing R) f
  have fe := fe_of_field hL.globalFns _ ht₁ ht (fe_of_pull hD hL.globalFns _ hT ht₁ ht' hf'
    (fe_of_expandsAt hR' U'.toUnifPre (fun s => ((U'.expand k hk).1 s).exists) hE' ht'))
  let E₀ : Fam D.toPre (FractionRing R) k := ⟨t, fe⟩
  refine ⟨(algebraMap R (FractionRing R) r)⁻¹ • E₀, r, hr, σ, f, hσ, fun α => ?_, hf⟩
  refine (FieldBaseChange.secScal_iff_val D.toPre.P.isLB _ _ _ _).2 fun y J hJ => ?_
  have hm := hJ.mem (DegPre.famφ D.toPre (FractionRing R) α) (𝟙 _)
  have hw : (DegPre.BF D.toPre (FractionRing R)).hom =
      (fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left ≫ jK R :=
    (Over.w (fst (TF (R := R) (FractionRing R)) D.toPre.P.A)).symm.trans (congrArg (_ ≫ ·)
      ((congrArg (· ≫ jK R) (Spec.map_id _ : jFK (R := R) (FractionRing R) = 𝟙 _)).trans (Category.id_comp _)))
  have e₁ : gs (𝟙 _) y ⊤ (scal (DegPre.BF D.toPre (FractionRing R)).hom r) =
      cst (V := FractionRing R) (𝟙 _ ≫ (fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left) y
        (algebraMap R (FractionRing R) r) := by
    rw [ExpInt.gs_scal, hw, ← Category.assoc]
    exact cst_comp _ _ _ _
  have e₂ : sval (((algebraMap R (FractionRing R) r)⁻¹ • E₀).s α) (𝟙 _) y J =
      cst (V := FractionRing R) (𝟙 _ ≫ (fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left) y
        (algebraMap R (FractionRing R) r)⁻¹ * sval (t α) (𝟙 _) y J :=
    (gs_mul _ y _ hm _ _).trans (congrArg₂ (· * ·) ((gs_res _ y le_top hm _).trans
      (gs_pull _ (fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left y ⊤ trivial _)) rfl)
  rw [SectionScalarValuation.secScal_sval (ht α) _ y hJ, e₁, e₂, ← _root_.mul_assoc, ← H1.cst_mul,
    mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2 hr), H1.cst_one, _root_.one_mul]
end GlobalTheory.UnifDescent
