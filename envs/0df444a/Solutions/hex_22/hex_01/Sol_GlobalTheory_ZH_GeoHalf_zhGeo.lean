-- Prove2me | solution 1 for GlobalTheory.ZH.GeoHalf.zhGeo
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:08:42.615673+00:00
-- url     : https://prove2.me/submissions/2c4426da-9688-4906-964b-f2c091ba6e04

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_20.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_OLinBaseChangeSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecOfIso
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPointStatement
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianGroupSchemeCubicalBundleClosureStatement
import Definitions.hex_dc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianLocusEqTrivialTorusLocusProperStatement
import Definitions.hex_d5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelCoordinatesLocalBasisStatement
import Definitions.hex_77.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomainStatement
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseFactsHasGeoExistsClos
import Definitions.hex_00.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTwistSections
import Definitions.hex_3c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPullback
import Definitions.hex_b2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionExtendingTorsionPointsSupport
import Definitions.hex_97.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSectionsIndependentOnClosedFibreStatement
import Definitions.hex_d0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CharEqZeroOfIsProper
import Definitions.hex_33.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyOfFourPropertiesGroupSchemeStatement
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianSchemeUniformisationExistsGeometric
import Theorems.hex_31.hex_91.Thm_GlobalTheory_T_abelianLocus_eq_trivial_torus_locus_proper
import Theorems.hex_49.hex_5b.Thm_GlobalTheory_T_closure_tests_exist_and_reduction_independent
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_T_exists_semiAbelian_groupScheme_cubical_bundle_closure
import Theorems.hex_ce.hex_a7.Thm_GlobalTheory_T_exists_uniformisation_completeLocalNormalDomain
import Theorems.hex_63.hex_30.Thm_GlobalTheory_T_fibre_eq_specialFibre_of_reduction_indep
import Theorems.hex_60.hex_f0.Thm_GlobalTheory_T_hasGeometricTest_of_hasUniformisedTest
import Theorems.hex_e5.hex_f4.Thm_GlobalTheory_T_hasGradedCharts_near_generic_point_closure
import Theorems.hex_48.hex_8b.Thm_GlobalTheory_T_nonempty_abelianSchemeProjectiveClosure
import Theorems.hex_58.hex_98.Thm_GlobalTheory_T_nonempty_closureExtension_abelianScheme
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_T_nonempty_of_fourProperties_groupScheme
import Theorems.hex_8f.hex_8d.Thm_GlobalTheory_T_thetaModel_coordinates_local_basis
import Theorems.hex_d7.hex_3a.Thm_GlobalTheory_T_thetaSections_independent_on_closed_fibre
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_T_thetaSystem_hasTests_of_real_point
import Theorems.hex_32.hex_de.Thm_GlobalTheory_ZH_AbelianLocus_abelian_locus
import Theorems.hex_ea.hex_25.Thm_GlobalTheory_ZH_GeoHalf_zhGeo_of
import Theorems.hex_95.hex_28.Thm_GlobalTheory_ZH_ThetaData_exists_theta
import Theorems.hex_7d.hex_7f.Thm_GlobalTheory_ZH_TorsionSection_exists_section
import Theorems.hex_a2.hex_39.Thm_GlobalTheory_ZH_TorsionValue_torsSec
import Theorems.hex_aa.hex_f1.Thm_GlobalTheory_ZH_baseFacts_of_isEE
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
namespace GlobalTheory.ZH
theorem baseFacts_hasGeo_exists_clos : GlobalTheory.UT.LL → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.Big → ρ.HasU → S.Over₀ M U₀ → S.IsEE M U₀ EE → BaseFacts S M U₀ EE ∧ ρ.HasGeo ∧ ∃ (Q : Clos ρ M U₀ EE) (ex : Q.Ext), ex.core.HasTests ∧ ex.core.Indep ∧ ex.core.Fib ∧ ex.core.HasCharts := by
  intro hL hT o Ω _ _ _ _ S ρ M U₀ EE hB hU hO hE
  have hTests : S.HasTests := by
    intro p _ y hy
    obtain ⟨_, _, τ, _⟩ := hU p y hy ∅
    exact ⟨τ⟩
  have hF : BaseFacts S M U₀ EE := baseFacts_of_isEE o Ω S M U₀ EE hTests hO hE
  have hG : ρ.HasGeo := GlobalTheory.T.hasGeometricTest_of_hasUniformisedTest hL hT o Ω S ρ hB hU
  obtain ⟨Q⟩ := GlobalTheory.T.nonempty_abelianSchemeProjectiveClosure hL o Ω S ρ M U₀ EE hF
  obtain ⟨ex⟩ := GlobalTheory.T.nonempty_closureExtension_abelianScheme hL o Ω S ρ M U₀ EE hF Q
  obtain ⟨h₁, h₂⟩ := GlobalTheory.T.closure_tests_exist_and_reduction_independent hL o Ω S ρ M U₀ EE hF Q ex hB hG
  have h₃ : ex.core.Fib := GlobalTheory.T.fibre_eq_specialFibre_of_reduction_indep ex.core h₂
  exact ⟨hF, hG, Q, ex, h₁, h₂, h₃, GlobalTheory.T.hasGradedCharts_near_generic_point_closure hL o Ω S ρ M U₀ EE hF Q ex hB hG h₃⟩
end GlobalTheory.ZH
end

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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
theorem solution : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → GlobalTheory.Published.SemistableReductionSt → ThmUSt → Laws → Laws2 → Laws3 → Laws4 → Laws5 → UTorsSt → ZHGeoSt := by
  exact GlobalTheory.ZH.GeoHalf.zhGeo_of @GlobalTheory.T.thetaSystem_hasTests_of_real_point @GlobalTheory.T.exists_semiAbelian_groupScheme_cubical_bundle_closure @GlobalTheory.T.abelianLocus_eq_trivial_torus_locus_proper @GlobalTheory.T.thetaModel_coordinates_local_basis @GlobalTheory.T.exists_uniformisation_completeLocalNormalDomain @GlobalTheory.ZH.baseFacts_hasGeo_exists_clos @GlobalTheory.ZH.ThetaData.exists_theta @GlobalTheory.ZH.TorsionValue.torsSec @GlobalTheory.ZH.TorsionSection.exists_section @GlobalTheory.T.thetaSections_independent_on_closed_fibre @GlobalTheory.ZH.AbelianLocus.abelian_locus @GlobalTheory.T.nonempty_of_fourProperties_groupScheme
