-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.hopfFieldSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:33:50.50093+00:00
-- url     : https://prove2.me/submissions/0fbb0b4b-eb9e-42c2-a256-ea636e879d3f

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_0f.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormulaStatement
import Definitions.hex_02.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryDegreeZeroStatement
import Definitions.hex_44.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1FormulaPositiveDegreeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1DegreeZeroFormulaStatement
import Definitions.hex_64.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialValueOfFactorPullbacksStatement
import Definitions.hex_09.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFaceOfOneCocycleEqZeroStatement
import Definitions.hex_ad.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMapsStatement
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionMulLeftRightAndOneStatement
import Definitions.hex_e4.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLinearInFunctionalStatement
import Definitions.hex_63.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitUniversalEqPullbackBoxEvaluationStatement
import Definitions.hex_2e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxEvaluationPullbackLeftRightStatement
import Definitions.hex_ab.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormulaStatement
import Definitions.hex_71.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeCocyclesLiftToNerveStatement
import Definitions.hex_3d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeComparisonIndependentOfChoiceStatement
import Definitions.hex_8b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductCompatibleWithComparisonStatement
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SteinCocyclesDegreeZeroAreConstantsStatement
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFunctorCategoryOfMeetLatticeStatement
import Definitions.hex_6a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorSpaceHasBasisOfDimensionStatement
import Definitions.hex_60.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorSquareTransportAlongEquivStatement
import Definitions.hex_af.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferSumProjectionsDegreeZero
import Theorems.hex_d2.hex_03.Thm_GlobalTheory_CompanionTheory_HopfC_package
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_0e.hex_74.Thm_GlobalTheory_CompanionTheory_HopfC_HH_mk_eq_mk
import Theorems.hex_e4.hex_1d.Thm_GlobalTheory_CompanionTheory_HopfC_HH_mk_surjective
import Theorems.hex_e2.hex_96.Thm_GlobalTheory_T_contraction_lowering_derivation_formula
import Theorems.hex_15.hex_24.Thm_GlobalTheory_T_cup_product_compatible_with_comparison
import Theorems.hex_85.hex_f9.Thm_GlobalTheory_T_exteriorSquare_transport_along_equiv
import Theorems.hex_4a.hex_e7.Thm_GlobalTheory_T_finite_functor_category_of_meet_lattice
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_T_low_degree_cocycles_lift_to_nerve
import Theorems.hex_34.hex_5e.Thm_GlobalTheory_T_low_degree_comparison_independent_of_choice
import Theorems.hex_f5.hex_6b.Thm_GlobalTheory_T_stein_cocycles_degree_zero_are_constants
import Theorems.hex_e6.hex_4f.Thm_GlobalTheory_T_vector_space_has_basis_of_dimension
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution : CxSt → DictSt → LowSt → HopfFieldSt := by
  intro hcc hdict _ R _ P _ _ F g hR hStein hfree hexact hHopf
  haveI : ∀ p, Finite (Fin (p + 1) ⥤ Pᵒᵖ) := fun p => GlobalTheory.T.finite_functor_category_of_meet_lattice p
  obtain ⟨D, _, G, π, m, hπ, hprimc, hb⟩ := hHopf
  obtain ⟨T₀, ε, hcc'⟩ := hb trivial
  obtain ⟨u₁, u₂, hF1, hF2, sF1, sF2⟩ := GlobalTheory.T.low_degree_cocycles_lift_to_nerve hdict F
  obtain ⟨u₁E, u₂E, hE1, hE2, conjLinearRankOne, sE2⟩ := GlobalTheory.T.low_degree_cocycles_lift_to_nerve hdict (MainStatements.Hodge.box F)
  obtain ⟨u₁G, u₂G, hG1, hG2, sG1, sG2⟩ := GlobalTheory.T.low_degree_cocycles_lift_to_nerve hdict G
  have nm := GlobalTheory.T.low_degree_comparison_independent_of_choice F G m u₁.toLinearMap u₁G.toLinearMap u₂.toLinearMap u₂G.toLinearMap
    hF1 hG1 hF2 hG2 sF1 sF2
  have nπ := GlobalTheory.T.low_degree_comparison_independent_of_choice (MainStatements.Hodge.box F) G π u₁E.toLinearMap u₁G.toLinearMap
    u₂E.toLinearMap u₂G.toLinearMap hE1 hG1 hE2 hG2 conjLinearRankOne sE2
  have nl := GlobalTheory.T.low_degree_comparison_independent_of_choice F (MainStatements.Hodge.box F) (MainStatements.Hodge.boxL F) u₁.toLinearMap
    u₁E.toLinearMap u₂.toLinearMap u₂E.toLinearMap hF1 hE1 hF2 hE2 sF1 sF2
  have nr := GlobalTheory.T.low_degree_comparison_independent_of_choice F (MainStatements.Hodge.box F) (MainStatements.Hodge.boxR F) u₁.toLinearMap
    u₁E.toLinearMap u₂.toLinearMap u₂E.toLinearMap hF1 hE1 hF2 hE2 sF1 sF2
  have ne := GlobalTheory.T.low_degree_comparison_independent_of_choice (MainStatements.Hodge.box F) F (MainStatements.Hodge.boxE F T₀ ε)
    u₁E.toLinearMap u₁.toLinearMap u₂E.toLinearMap u₂.toLinearMap hE1 hF1 hE2 hF2 conjLinearRankOne sE2
  have hcomm := GlobalTheory.T.cup_product_compatible_with_comparison F u₁.toLinearMap u₂.toLinearMap hF1 hF2 sF1
  simp only [LinearEquiv.coe_coe] at nm nπ nl nr ne hcomm
  have hcF := hcc R Pᵒᵖ F
  have hdd : ∀ f : MainStatements.Hodge.Cn F 0,
      MainStatements.Hodge.dn F 1 (MainStatements.Hodge.dn F 0 f) = 0 :=
    fun f => LinearMap.congr_fun (hcF.1 0) f
  obtain ⟨hS, hS0⟩ := GlobalTheory.T.stein_cocycles_degree_zero_are_constants hdict F hStein
  have hprim : ∀ x : GlobalTheory.CompanionTheory.HopfC.HH F 1, GlobalTheory.CompanionTheory.HopfC.pullH m 1 x =
      GlobalTheory.CompanionTheory.HopfC.pullH π 1 (GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxL F) 1 x + GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxR F) 1 x) := by
    intro x
    obtain ⟨c, rfl⟩ := u₁.surjective x
    rw [← nm.1 c, hprimc c, nπ.1]
    congr 1
    rw [map_add, nl.1, nr.1]
  have hcHH : ∀ (y : GlobalTheory.CompanionTheory.HopfC.HH F 2) (w : GlobalTheory.CompanionTheory.HopfC.HH (MainStatements.Hodge.box F) 2),
      GlobalTheory.CompanionTheory.HopfC.pullH π 2 w = GlobalTheory.CompanionTheory.HopfC.pullH m 2 y → GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxE F T₀ ε) 2 w = y := by
    intro y w h
    obtain ⟨c, rfl⟩ := u₂.surjective y
    obtain ⟨d, rfl⟩ := u₂E.surjective w
    rw [← nπ.2 d, ← nm.2 c] at h
    rw [← ne.2 d, hcc' c d (u₂G.injective h)]
  obtain ⟨one, D', τ, hone_eq, hcup1, hD0, hDs, hτm, hτ1, hτ2⟩ :=
    GlobalTheory.CompanionTheory.HopfC.package hR F hdd hS G π m hπ hprim T₀ ε hcHH
  obtain ⟨b⟩ := GlobalTheory.T.vector_space_has_basis_of_dimension hR g hfree
  have hsub : Subsingleton (GlobalTheory.CompanionTheory.HopfC.HH F (g + 2)) := by
    refine ⟨fun a a' => ?_⟩
    obtain ⟨a, rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective F (g + 2) a
    obtain ⟨a', rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective F (g + 2) a'
    rw [GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_mk]
    have ha : MainStatements.Hodge.dn F (g + 1 + 1) a.1 = 0 := LinearMap.mem_ker.mp a.2
    have ha' : MainStatements.Hodge.dn F (g + 1 + 1) a'.1 = 0 := LinearMap.mem_ker.mp a'.2
    obtain ⟨y, hy⟩ := (hexact (g + 1) (by omega) (a.1 - a'.1)).mp (by rw [map_sub, ha, ha', sub_zero])
    exact LinearMap.mem_range.mpr ⟨y, hy⟩
  have hone : ∀ r : R, r • one = 0 → r = 0 := by
    intro r hr
    apply hS0 r
    rw [hone_eq, ← map_smul, GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_zero] at hr
    exact (Submodule.mem_bot R).mp hr
  obtain ⟨e, he⟩ := GlobalTheory.T.contraction_lowering_derivation_formula (GlobalTheory.CompanionTheory.HopfC.HH F) g (b.map u₁) one
    (fun n => GlobalTheory.CompanionTheory.HopfC.Lc F n) D' τ hone hcup1 hD0 hDs hτm hτ1 hτ2 hsub
  exact GlobalTheory.T.exteriorSquare_transport_along_equiv u₁ u₂ _ (GlobalTheory.CompanionTheory.HopfC.Lc F 1) hcomm e he
end GlobalTheory.CompanionTheory.HopfC
