-- Prove2me | solution 1 for GlobalTheory.ZH.UFib.nonempty_fibOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:37.196925+00:00
-- url     : https://prove2.me/submissions/79d9e6d1-a53b-4abc-a1f6-9f64fa7ab818

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChangeStatement
import Definitions.hex_38.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumOfTorusCoordsStatement
import Definitions.hex_ee.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumBaseChangeMapsStatement
import Definitions.hex_46.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrincipalPolarisationAbelianFibreStatement
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtChartsStatement
import Definitions.hex_d0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPullbackMulGeneratorStatement
import Definitions.hex_07.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLinCombIffPullbackMulGeneratorStatement
import Definitions.hex_41.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SameCoordsOfGermsCommonUnitStatement
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPurePullbackSectionMulWeightGeneratorStatement
import Definitions.hex_de.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionReductionStatement
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_79.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyGeometricSpecialFibreUniformised
import Theorems.hex_57.hex_1a.Thm_GlobalTheory_ZH_UFib_exists_fibre
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_ZH_UFib_formEq_fam
import Theorems.hex_7b.hex_a5.Thm_GlobalTheory_ZH_UFib_isLin_pullSec
import Theorems.hex_72.hex_71.Thm_GlobalTheory_ZH_UFib_isPart_sumSec
import Theorems.hex_cf.hex_1c.Thm_GlobalTheory_ZH_UFib_exists_good_at
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_50.hex_b1.Thm_GlobalTheory_T_exists_principalPolarisation_abelianFibre
import Theorems.hex_2e.hex_a0.Thm_GlobalTheory_T_exists_pureWeight_section_reduction
import Theorems.hex_f9.hex_68.Thm_GlobalTheory_T_exists_section_pullback_mul_generator
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_T_isLinComb_iff_pullback_mul_generator
import Theorems.hex_f9.hex_ba.Thm_GlobalTheory_T_isPure_pullbackSection_mul_weightGenerator
import Theorems.hex_ef.hex_90.Thm_GlobalTheory_T_sameCoords_of_germs_common_unit
import Theorems.hex_4e.hex_d9.Thm_GlobalTheory_T_testField_finite_over_padic
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_T_twistedPower_sectionBasis_baseChange
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_a0.hex_6e.Thm_GlobalTheory_ZJ_kb_isAlgClosed_and_conj
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_ae.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib
namespace GlobalTheory.ZH.UFib
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (N : ℕ), 1 ≤ N → Nonempty (u.FibOf N) := by
  intro hLL o Ω _ _ _ _ S ρ p _ y₀ u N hN
  have hloc : IsLocalHom u.j := (GlobalTheory.T.testField_finite_over_padic o Ω S ρ p y₀ u).2.1
  have : IsAlgClosed (kb p) := (GlobalTheory.ZJ.kb_isAlgClosed_and_conj p).1
  have hL := u.D.toPre.P.isLB
  let φ : u.V →+* kb p := (IsLocalRing.residue (OO p)).comp u.j
  let f₀ : u.V ⧸ IsLocalRing.maximalIdeal u.V ^ (0 + 1) →+* kb p := Ideal.Quotient.lift _ φ fun a ha => by
    rw [zero_add, pow_one] at ha
    exact (IsLocalRing.residue_eq_zero_iff _).2 (map_nonunit u.j a ha)
  have hf : spMap f₀ ≫ thick u.V (IsLocalRing.maximalIdeal u.V) 0 = spMap φ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hf' : spMap φ = rPt p ≫ spMap u.j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨Φ, r₀, xe, π, h₁, h₂, h₃, h₄, h₅, ⟨c⟩⟩ :=
    exists_fibre (IsLocalRing.maximalIdeal u.V) u.D.toPre 0 u.G (u.U.gt 0) (kb p) (spMap f₀) N
  rw [hf] at h₂
  obtain ⟨pol, hpol⟩ := GlobalTheory.T.exists_principalPolarisation_abelianFibre hLL.1.polBaseChange _ Φ _ u.D.toPre _ π h₂ xe h₄ N ⟨c⟩
  let t := fun α : u.D.toPre.X => LB.pullGen u.D.toPre.P.L _ _ ((u.U.gt 0).t α) r₀
  have ht : ∀ α, (t α).IsGen := fun α => DVR.pullGen_isGen _ _ _ _ ((u.U.gt 0).t_gen α) r₀
  have hw : ∀ α, GenWt Φ.D.i (t α) (xe.symm α) := fun α => by
    obtain ⟨χ, rfl⟩ := xe.surjective α
    rw [xe.symm_apply_apply]
    exact h₅ χ
  have hF := fun α => formEq_fam u.D.toPre (u.U.gt 0).pG α N r₀ Φ.D.q.left π h₃
  let pb := fun α (β : u.D.toPre.SecB N α) => DVR.pullSec u.D.toPre.P.L (u.D.toPre.famφB α) (DegPre.famε N) β π
  choose red hred using fun α (β : u.D.toPre.SecB N α) =>
    GlobalTheory.T.exists_section_pullback_mul_generator _ Φ _ _ hL π N c _ _ _ _ _ _ (t α) (ht α) (hF α) (pb α β)
  have hpure : ∀ α β, Φ.Pure (xe.symm α) (red α β) := fun α β =>
    GlobalTheory.T.isPure_pullbackSection_mul_weightGenerator _ Φ _ _ hL π N c _ _ _ _ _ _ (t α) (ht α) _ (hw α) _ _ (hred α β)
  refine ⟨{
    Φ := Φ
    r := r₀ ≫ pullback.fst _ _
    cart := (h₁.comp (isGrpPullback_pullback u.G _)).congr (hf.trans hf') rfl
    xe := xe
    pol := pol
    dim := hpol
    red := red
    pure := hpure
    lin := fun α I _ β a gm₀ h => ?_
    basis := fun α I _ β hβ ψ hψ => ?_
    exp := fun J σ f hσ => ?_ }⟩
  · exact (GlobalTheory.T.isLinComb_iff_pullback_mul_generator _ Φ _ _ hL π N c _ _ _ _ _ _ (t α) (ht α) I _ _ _ _ _ (fun i => hred α (β i)) (hred α gm₀)).1
      (isLin_pullSec φ _ _ _ _ _ π h₂.1.w β a gm₀ h)
  · obtain ⟨b, hb⟩ := GlobalTheory.T.exists_pureWeight_section_reduction _ Φ _ _ hL π N c _ _ _ _ _ _ (t α) (ht α) (hF α) _ (hw α) ψ hψ
    exact (existsUnique_congr fun a => GlobalTheory.T.isLinComb_iff_pullback_mul_generator _ Φ _ _ hL π N c _ _ _ _ _ _ (t α) (ht α) I _ _ _ _ a
      (fun i => hred α (β i)) hb).1
      (GlobalTheory.T.twistedPower_sectionBasis_baseChange GlobalTheory.twistBaseChange u.V u.D.toPre N hN α _ φ _ _ π h₂.1 I β hβ b)
  · choose T hT using fun i => DVR.expandsAt_val u.U.toUnifPre 0 N (σ i) (f i) (hσ i)
    have hv : ∀ α (β : u.D.toPre.SecB N α) (Z : Scheme.{0}) (r : Z ⟶ Φ.G.left) (z : Z) J', Good u.D.toPre.P.L z J' →
        ∀ l, r z ∈ Φ.D.q.left ⁻¹ᵁ Φ.N₀.U l → J' (r ≫ Φ.D.q.left ≫ π) = c.idx l →
        gs r z (Φ.D.q.left ⁻¹ᵁ Φ.N₀.U l) ((red α β).f l) =
          sval β ((r ≫ r₀) ≫ DVR.pGl u.U.toUnifPre 0) z J' * (val (DVR.tG u.U.toUnifPre 0 α) (r ≫ r₀) z J').val := by
      intro α β Z r z J' hJ l hl e
      refine (hred α β Z r z J' hJ l hl e).trans (congrArg₂ (· * ·) ?_ (congrArg Units.val (val_pull hJ _ _ _)))
      refine (DVR.SectionScalarValuation.sval_pullSec _ _ _ _ _ z hJ).trans ?_
      rw [Category.assoc, h₃, ← Category.assoc]
    refine ⟨fun i => sumSec (T i) (fun α => red α (f i α)), fun i α =>
      isPart_sumSec Φ xe.symm xe.symm.injective (T i) _ (fun α => hpure α _) (fun α hα l => ?_) α, fun x v => ?_⟩
    · refine fn_ext fun y hy => ?_
      obtain ⟨J', hJ, e⟩ := exists_good_at hL y (𝟙 _ ≫ Φ.D.q.left ≫ π) (c.idx l) (c.le l hy)
      refine (hv α _ _ (𝟙 _) y J' hJ l hy e).trans (Eq.trans ?_ (DVR.gs_zero (𝟙 _) y _ hy).symm)
      rw [(hT i _ _ y J' hJ).1 α hα, zero_mul]
    · refine GlobalTheory.T.sameCoords_of_germs_common_unit _ _ _ _ _ (DVR.linComb_isLB _ u.U.LG.isLB _ _) J _ σ x.left _ (fun z l l' hl hl' => ?_) v
      obtain ⟨J', hJ, e⟩ := exists_good_at hL z (x.left ≫ Φ.D.q.left ≫ π) (c.idx l) (c.le l hl)
      obtain ⟨jL, rfl⟩ : ∃ jL, l' = fun _ => jL := ⟨l' 0, funext fun i => congrArg l' (Subsingleton.elim i 0)⟩
      refine ⟨DVR.wv u.U.toUnifPre 0 (x.left ≫ r₀) z (J' ((x.left ≫ r₀) ≫ DVR.pGl u.U.toUnifPre 0)) jL ^ N,
        fun i => Eq.trans ?_ (((hT i _ (x.left ≫ r₀) z J' hJ).2 jL (Set.mem_iInter.1 hl' 0)).symm.trans ?_)⟩
      · exact (DVR.gs_fsum x.left z _ hl _ _).trans (Finset.sum_congr rfl fun α _ => hv α _ _ _ z J' hJ l hl e)
      · exact congrArg (fun q => _ * DVR.sv u.U.toUnifPre N (σ i) q z jL) (Category.assoc _ _ _)
end GlobalTheory.ZH.UFib
