-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.ConjPt.fibre_vals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:17.268386+00:00
-- url     : https://prove2.me/submissions/0fffa1e9-6e69-43f0-8035-02294bf541ee

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Theorems.hex_22.hex_5b.Thm_GlobalTheory_Poinc_Sep_ConjPt_kap_rel
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_22.hex_ee.Thm_GlobalTheory_RatioVal_gs_specMap
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_eb.hex_0a.Thm_GlobalTheory_UT_SymFrame_normd_one
import Theorems.hex_9a.hex_42.Thm_GlobalTheory_UT_TorusWeight_normd_one
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ConjPt
open GlobalTheory.UT.SymFrame
open GlobalTheory.VVRank
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V} {K : Type} [Field K] {B : Over (Sp K)} [GrpObj B]
namespace GlobalTheory.Poinc.Sep.ConjPt
theorem _root_.solution {N : ℕ} {b : 𝟙_ (Over (Sp V)) ⟶ D.P.A} (hb : b ^ N = 1) (Ψ : LB.Gen (psiLB D.P N b))
    {κ : LB.Gen (kapLB D (𝟙 D.P.A ^ N) (N ^ 2) 1)} (hκ : Normd κ)
    {κ' : LB.Gen (kapLB D (𝟙 D.P.A ^ (N + 1)) ((N + 1) ^ 2) 1)} (hκ' : Normd κ') (ξ : Γ(Sp V, ⊤)ˣ)
    (h₁ : ∀ (T : Over (Sp V)) (z : T.left) (J), Good D.P.L z J →
      val Ψ (1 : T ⟶ D.P.A).left z J ^ N * val κ (toUnit T ≫ b).left z J = 1)
    (h₂ : ∀ (T : Over (Sp V)) (z : T.left) (J), Good D.P.L z J →
      val Ψ (1 : T ⟶ D.P.A).left z J ^ (N + 2) * val κ' (toUnit T ≫ b).left z J = gm T.hom z ⊤ ξ)
    (ev : V →+* K) {p : B.left ⟶ D.P.A.left} (hp : IsGrpPullback B D.P.A (spMap ev) p)
    {β : 𝟙_ (Over (Sp K)) ⟶ B} (hβ : β.left ≫ p = spMap ev ≫ b.left)
    (z : (𝟙_ (Over (Sp K))).left) (J) (hJ : Good D.P.L z J) :
    val Ψ ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J ^ N * val κ (β.left ≫ p) z J = 1 ∧
    (val Ψ ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J ^ (N + 2) * val κ' (β.left ≫ p) z J).val =
      GlobalTheory.RatioVal.germConst K z (ev ((Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom ξ.val)) ∧
    ev ((Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom ξ.val) ^ (N ^ 2) = 1 ∧
    val κ ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J = 1 ∧ val κ' ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J = 1 := by
  let T : Over (Sp V) := Over.mk ((𝟙_ (Over (Sp K))).hom ≫ spMap ev)
  have e₁ : (1 : T ⟶ D.P.A).left = (1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p :=
    (congrArg (fun q => q.left) (map_one (ptHom hp (𝟙_ _)))).symm
  have e₂ : (toUnit T ≫ b).left = β.left ≫ p := by
    rw [hβ]
    exact congrArg (· ≫ b.left) (Category.id_comp (spMap ev))
  have e₃ : (gm T.hom z ⊤ ξ).val =
      GlobalTheory.RatioVal.germConst K z (ev ((Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom ξ.val)) :=
    ((gs_unit _ z ⊤ trivial _).symm.trans (congrArg (fun q => gs q z ⊤ ξ.val) (Category.id_comp (spMap ev)))).trans
      (GlobalTheory.RatioVal.gs_specMap ev z _)
  have a₁ := h₁ T z J hJ
  have a₂ := h₂ T z J hJ
  have a₃ := kap_rel hκ hκ' (toUnit T ≫ b) (by rw [← MonObj.comp_pow, hb, MonObj.comp_one]) z J hJ
  have a₄ : gm T.hom z ⊤ ξ ^ (N ^ 2) = 1 := by
    rw [← a₂, mul_pow, a₃, ← pow_mul, show (N + 2) * N ^ 2 = N * (N * (N + 2)) by ring, pow_mul, ← mul_pow, a₁, one_pow]
  have a₅ := normd_one hκ (T := T) hJ
  have a₆ := normd_one hκ' (T := T) hJ
  rw [e₁] at a₅ a₆
  rw [e₁, e₂] at a₁ a₂
  refine ⟨a₁, (congrArg Units.val a₂).trans e₃, (GlobalTheory.RatioVal.germConst K z).injective ?_, a₅, a₆⟩
  rw [map_pow, map_one, ← e₃]
  exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val a₄)
end GlobalTheory.Poinc.Sep.ConjPt
