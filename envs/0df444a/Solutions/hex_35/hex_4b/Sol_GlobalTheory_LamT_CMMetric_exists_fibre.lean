-- Prove2me | solution 1 for GlobalTheory.LamT.CMMetric.exists_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:25.556071+00:00
-- url     : https://prove2.me/submissions/17436f2f-75b9-4464-ad05-31b25faadb64

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_GramStdBasisPosDefAndHq
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_6a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamLenOfIsHerm
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataBaseChangeKeyPullback
import Definitions.hex_37.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KeyPBIdOfKeyPB
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsAppellHumbertUniformisationOfKeyDatumIso
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_e7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMetricDataCmPointComplexEmbedding
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_fa.hex_07.Thm_GlobalTheory_Frames_secNZ_of_secGen
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_a2.hex_49.Thm_GlobalTheory_LamT_fibKey_keyPB
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_LamT_nonempty_fibKey
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e9.hex_1c.Thm_GlobalTheory_SecTieEx_secTie_exists_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.LamT GlobalTheory.LamT.CMMetric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
namespace GlobalTheory.LamT.CMMetric
theorem _root_.solution {K : Type} [Field K] (σ : K →+* ℂ) {x x₀ : Sp K ⟶ Xo.X} (hx : x₀ = x) (Φ : FibKey Xo K x)
    (s : LB.Sec (PPx x₀)) (hs : SecTie Φ.m Φ.th s) (x' : Sp ℂ ⟶ Xo.X) (s' : LB.Sec (PPx x')) (hg : SecGen x' s')
    (hx' : x' = spMap σ ≫ x₀) (hb : SecBC σ 1 x₀ x' s s') (hpq : 1 ≤ Dw.p + Dw.q) :
    ∃ Φ' : FibKey Xo ℂ x', SecTie Φ'.m Φ'.th s' ∧ KeyPB Φ'.key Φ.key σ ∧
      ∀ (e : Φ'.T.g = Φ.T.g) (cf : Fin Φ.T.g → K) (w : epsR K ⟶ Φ.T.t.G), IsLieComb cf Φ.v w →
        ∃ w' : epsR ℂ ⟶ Φ'.T.t.G, IsLieComb (fun i => σ (cf i)) (fun i => Φ'.v (i.cast e.symm)) w' ∧
          w'.left ≫ Φ'.m.φ = spMap (Formalism.L2.Pj.dualMap σ) ≫ w.left ≫ Φ.m.φ := by
  subst hx
  obtain ⟨Φ₀⟩ := nonempty_fibKey E H Dw l Xo ℂ x' hpq
  obtain ⟨-, t2, t3⟩ := GlobalTheory.SecTieEx.secTie_exists_unique E H Dw l Xo ℂ x' Φ₀.T.t Φ₀.m
  obtain ⟨th, hth⟩ := t2 s'
  have hne := (t3 th s' hth).2.1 (secNZ_of_secGen GlobalTheory.lawsFieldsSeparately.2.1 E H Dw l Xo ℂ x' s' hg)
  obtain ⟨e, v', hv', hK, hv⟩ := GlobalTheory.LamT.fibKey_keyPB E H Dw l Xo K ℂ σ x₀ x' Φ { Φ₀ with th := th, th_ne := hne } s s' hx' hs hth hb
  refine ⟨{ Φ₀ with th := th, th_ne := hne, v := v', basis := hv' }, hth, hK, fun _ cf w hw => ?_⟩
  have hp := Φ.m.cart.1
  have hc : IsGrpPullback Φ₀.T.t.G Xo.univ.t.G (spMap σ ≫ x₀) Φ₀.m.φ := hx' ▸ Φ₀.m.cart
  have w₁ : Φ₀.m.φ ≫ Xo.univ.t.G.hom = (Φ₀.T.t.G.hom ≫ spMap σ) ≫ x₀ := by rw [hc.1.w, Category.assoc]
  have hF : hp.lift _ _ w₁ ≫ Φ.m.φ = Φ₀.m.φ := hp.lift_fst _ _ _
  have hψ : IsGrpPullback Φ₀.T.t.G Φ.T.t.G (spMap σ) (hp.lift _ _ w₁) :=
    Φ.m.cart.cancel (by rw [hF]; exact hc) (hp.lift_snd _ _ _)
  generalize hp.lift _ _ w₁ = ψ at hF hψ
  have hov : ∀ j : Fin Φ.T.g, IsVecOver σ ψ (Φ.v j) (v' (j.cast e.symm)) := fun j => by
    obtain ⟨a, ha, -⟩ := existsUnique_isVecOver hψ.1 (Φ.v j)
    have : v' (j.cast e.symm) = a := by
      refine Over.OverMorphism.ext (hc.1.hom_ext ?_ ((Over.w _).trans (Over.w a).symm))
      refine (hv _).trans ?_
      rw [← hF, ← Category.assoc a.left, ha, Category.assoc]
      rfl
    rw [this]; exact ha
  obtain ⟨w', hw', -⟩ := existsUnique_isVecOver hψ.1 w
  refine ⟨w', (lieComb_baseChange K ℂ σ _ _ ψ hψ _ Φ.v w cf _ w' hov hw).1 hw', ?_⟩
  show w'.left ≫ Φ₀.m.φ = _
  rw [← hF, ← Category.assoc, hw', Category.assoc]
  rfl
end GlobalTheory.LamT.CMMetric
