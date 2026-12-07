-- Prove2me | solution 1 for GlobalTheory.CoverSec.frBor_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:14.510514+00:00
-- url     : https://prove2.me/submissions/fe9069e2-efe3-4829-bec7-f5351f6bc1b6

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetIntegralOfDefinite
import Definitions.hex_24.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtRedPf
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_4a.hex_24.Thm_Formalism_L2_Pj_LieRel_comb_iff
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_FrameLift_comb_iff
import Theorems.hex_76.hex_06.Thm_GlobalTheory_FrameLift_exists_pm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_FrameLift_exists_pm_iso
import Theorems.hex_97.hex_59.Thm_GlobalTheory_FrameLift_frOver_iff
import Theorems.hex_ac.hex_19.Thm_GlobalTheory_FrameLift_pm_cond
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_FrameLift_pm_ext
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_59.hex_df.Thm_GlobalTheory_FrameLift_pull_scal_iff
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_Frames_SecCalc_pm_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_PowBasis_comb_iff
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_9f.hex_2e.Thm_GlobalTheory_Reg_ChartInhab_comb_iff
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_83.hex_69.Thm_GlobalTheory_ThetaGeom_comb_iff
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_c9.hex_e9.Thm_GlobalTheory_TransferCompare_comb_iff
import Theorems.hex_e3.hex_44.Thm_GlobalTheory_TwistBC_Tr_comb_iff
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_TwistBC_comb_iff
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a9.hex_ad.Thm_GlobalTheory_WeightGen_pt_eq
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
open GlobalTheory GlobalTheory.CoverSec
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameLift
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n) {S : Type} [CommRing S] [Algebra c.F S]
  [Algebra d.c₂.F S]
namespace GlobalTheory.CoverSec
theorem _root_.solution (hG : GlobalFnsSt) {t : Ix Dw → Sˣ} {y y' : FrPt Xo c S} {y₂ y₂' : FrPt d.Xo₂ d.c₂ S}
    (h : FrOver d y₂ y) (h' : FrOver d y₂' y') (hb : FrBor t y₂ y₂') : FrBor t y y' := by
  obtain ⟨e, hu, w, p, hw, p₁, p₂, R⟩ := (frOver_iff d _ _).1 h
  obtain ⟨e', hu', w', p', hw', p₁', p₂', R'⟩ := (frOver_iff d _ _).1 h'
  obtain rfl : w = w' := rigidified_iso_unique hG (UnivPol.pol d.Xo₂) Xo.univ.t.PP.isLB d.m.φ w w' hw.1 hw'.1 _ _
    hw.2 hw'.2
  obtain ⟨p'', n', q₁, q₂, hn, -⟩ := exists_pm_iso d.m e'
  obtain rfl : p'' = p' := pm_ext (q₁.trans p₁'.symm) (q₂.trans p₂'.symm)
  obtain ⟨ex, au, a, a₁, a₂, ha⟩ := hb
  have ex' : y'.x = y.x := by rw [← e, ← e', ex]
  obtain ⟨b, b₁, b₂⟩ := exists_pm (G := Xo.univ.t.G) (x := y.x) (fst (Over.mk y'.x) Xo.univ.t.G).left
    (snd (Over.mk y'.x) Xo.univ.t.G).left (by rw [← ex']; exact pm_cond _)
  have sq : p'' ≫ b = a ≫ p := by
    refine pm_ext ?_ ?_
    · rw [Category.assoc, b₁, p₁', Category.assoc, p₁, ← Category.assoc, a₁]
    · rw [Category.assoc, b₂, p₂', Category.assoc, p₂, a₂]
  refine ⟨ex', fun τ i => ?_, b, b₁, b₂, ?_⟩
  · obtain ⟨cf, c₁, c₂, hcf⟩ := au τ i
    refine ⟨cf, c₁, c₂, ?_⟩
    have k := (comb_iff d.m e (fun j => (y₂.tan τ j).1) cf (ex ▸ (y₂'.tan τ i).1)).1 hcf
    rw [funext (hu τ), hu'] at k
    exact k
  · refine (pull_scal_iff b₁ (fst (Over.mk y.x) Xo.univ.t.G).left (toΓ S (t none)) y.s y'.s).2
      fun Z r z i hi => ?_
    obtain ⟨r₂, rfl⟩ : ∃ r₂, r = r₂ ≫ p'' := ⟨r ≫ n', by rw [Category.assoc, hn, Category.comp_id]⟩
    obtain ⟨j, hj⟩ := exists_chart d.Xo₂.univ.t.PP.isLB ((snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left (r₂ z))
    have hi' : d.m.φ ((snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left (r₂ z)) ∈ Xo.univ.t.PP.L.U i :=
      (congrArg (· ∈ Xo.univ.t.PP.L.U i) (pt_eq p₁' (r₂ z))).mp hi
    have k₁ := (pull_scal_iff a₁ (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left (toΓ S (t none)) y₂.s y₂'.s).1 ha Z r₂ z j hj
    have k₂ := R' Z r₂ z i j hi' hj
    have k₃ := R Z (r₂ ≫ a) z i j
      ((congrArg (fun t => d.m.φ t ∈ Xo.univ.t.PP.L.U i) (pt_eq a₁ (r₂ z))).mpr hi')
      ((congrArg (· ∈ d.Xo₂.univ.t.PP.L.U j) (pt_eq a₁ (r₂ z))).mpr hj)
    rw [Category.assoc r₂ a (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left, a₁] at k₃
    rw [k₁] at k₂
    have hb : (r₂ ≫ p'') ≫ b = (r₂ ≫ a) ≫ p := by rw [Category.assoc, sq, Category.assoc]
    rw [k₂, hb, k₃, Category.assoc (r₂ ≫ a) p, p₂, mul_left_comm]
end GlobalTheory.CoverSec
