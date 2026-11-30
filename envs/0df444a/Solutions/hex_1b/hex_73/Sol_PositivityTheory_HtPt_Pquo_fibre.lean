-- Prove2me | solution 1 for PositivityTheory.HtPt.Pquo.fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:52:32.959843+00:00
-- url     : https://prove2.me/submissions/71d52d67-e8f7-49b6-9ed4-12ed1d0b382d

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_b1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumOfTorusCoords
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_d6.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PquoFibre
import Theorems.hex_96.hex_31.Thm_PositivityTheory_HtPt_Pquo_exists_tq_baseChange_over
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_0c.hex_f3.Thm_GlobalTheory_LN_GenericPoint_lbIso_of_sabMap
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_LN_GenericPoint_lbIso_pull
import Theorems.hex_14.hex_4c.Thm_GlobalTheory_PureType_exists_baseChange
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_ff.hex_2b.Thm_GlobalTheory_ZH_UFib_exists_gtDatum_of_gtCoord
import Theorems.hex_50.hex_08.Thm_GlobalTheory_polBaseChange_holds
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pquo
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
attribute [local instance] SplitExt.free SplitExt.finite
namespace PositivityTheory.HtPt.Pquo
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (r : V →+* ℂ) (tV : SAB H (Sp V)), Function.Surjective r → RingHom.ker r = IsLocalRing.maximalIdeal V → ∀ (Pu : PELUnif (IsLocalRing.maximalIdeal V) tV) (P : AbPart tV (spMap r)), ∃ (Q : Out.PolAV (Sp ℂ)) (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X) (T : GlobalTheory.UU.TQ P.tK.G X) (β : T.B ≅ Q.A), IsMonHom β.hom ∧ LBIso P.tK.PP.L (Q.L.pull (T.q ≫ β.hom).left) := by
  intro E _ _ _ H V _ _ _ r tV _ hk Pu P
  obtain ⟨s, hs⟩ : ∃ s : V ⧸ IsLocalRing.maximalIdeal V ^ (0 + 1) →+* ℂ,
      s.comp (Ideal.Quotient.mk _) = r :=
    ⟨Ideal.Quotient.lift _ r fun a ha => by
      rw [zero_add, pow_one, ← hk] at ha
      exact ha, RingHom.ext fun _ => rfl⟩
  have e : spMap s ≫ Out.thick V (IsLocalRing.maximalIdeal V) 0 = spMap r := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hs]
  obtain ⟨Ex, -, d, π, hπ, hd, -⟩ := GlobalTheory.ZH.UFib.exists_gtDatum_of_gtCoord V _ Pu.D.toPre 0 tV.G (Pu.U.gt 0)
  have hG := isGrpPullback_pullback tV.G (Out.thick V (IsLocalRing.maximalIdeal V) 0)
  have w : P.m.φ ≫ tV.G.hom = (P.tK.G.hom ≫ spMap s) ≫ Out.thick V (IsLocalRing.maximalIdeal V) 0 := by
    rw [Category.assoc, e]
    exact P.m.cart.1.w
  obtain ⟨F, hF₁, hF₂⟩ : ∃ F : P.tK.G.left ⟶ (Out.thickObj V (IsLocalRing.maximalIdeal V) 0 tV.G).left,
      F ≫ pullback.fst tV.G.hom (Out.thick V (IsLocalRing.maximalIdeal V) 0) = P.m.φ ∧
      F ≫ (Out.thickObj V (IsLocalRing.maximalIdeal V) 0 tV.G).hom = P.tK.G.hom ≫ spMap s :=
    ⟨hG.1.lift _ _ w, hG.1.lift_fst _ _ w, hG.1.lift_snd _ _ w⟩
  have hF : IsGrpPullback P.tK.G (Out.thickObj V (IsLocalRing.maximalIdeal V) 0 tV.G) (spMap s) F :=
    IsGrpPullback.cancel hG (P.m.cart.congr e.symm hF₁.symm) hF₂
  obtain ⟨T, p, hp, hq⟩ := exists_tq_baseChange_over _ _ _ _ _ _ _ hF (GlobalTheory.UU.TQ.ofGtDatum d)
  obtain ⟨Q, φ, -, hφ, hQ⟩ := GlobalTheory.PureType.exists_baseChange GlobalTheory.polBaseChange_holds (spMap r) Pu.D.toPre.P
  obtain ⟨β, hβ, hβ'⟩ := grpPullback_iso ((IsGrpPullback.comp hp hπ).congr e rfl) hφ
  refine ⟨Q, Ex.X, inferInstance, inferInstance, inferInstance, T, β, hβ, ?_⟩
  have hc : (T.q ≫ β.hom).left ≫ φ = F ≫ (Pu.U.gt 0).pG.left := by
    rw [Over.comp_left, Category.assoc, hβ', ← hd]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) hq).trans (Category.assoc _ _ _))
  have h₁ : LBIso P.tK.PP.L (tV.PP.L.pull P.m.φ) := GlobalTheory.LN.GenericPoint.lbIso_of_sabMap P.m
  have h₂ : LBIso (Pu.U.LG.L.pull P.m.φ) (Pu.D.toPre.P.L.pull ((T.q ≫ β.hom).left ≫ φ)) :=
    LBIso.chartPull (chartPullSame Pu.U.LG.L _ _ _ F fun _ => hF₁.symm)
      (chartPullSame Pu.D.toPre.P.L _ _ _ F fun _ => hc) ⟨Pu.U.w 0, Pu.U.w_gen 0⟩
  rw [Pu.bundle] at h₂
  have h₃ : LBIso (Q.L.pull (T.q ≫ β.hom).left) (Pu.D.toPre.P.L.pull ((T.q ≫ β.hom).left ≫ φ)) :=
    GlobalTheory.LN.GenericPoint.lbIso_pull hQ _ rfl
  exact LBIso.trans P.tK.PP.isLB (pull_isLB tV.PP.isLB _) (pull_isLB Q.isLB _) h₁
    (LBIso.trans (pull_isLB tV.PP.isLB _) (pull_isLB Pu.D.toPre.P.isLB _) (pull_isLB Q.isLB _) h₂ h₃.symm)
end PositivityTheory.HtPt.Pquo
