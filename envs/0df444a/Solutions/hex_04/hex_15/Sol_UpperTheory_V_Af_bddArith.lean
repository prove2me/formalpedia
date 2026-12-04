-- Prove2me | solution 1 for UpperTheory.V.Af.bddArith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:07:58.437746+00:00
-- url     : https://prove2.me/submissions/25f06d47-3b56-4bd4-9272-9065d8a039b7

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_08.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyRankEqHomologyRank
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyBoundedEquiv
import Definitions.hex_35.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologySumBound
import Definitions.hex_f2.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RepResolutionExists
import Definitions.hex_8e.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExtVanishingOfResolutionEndo
import Definitions.hex_f2.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RankCohHomOfRankHomology
import Definitions.hex_96.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PermutationModuleHomologyRank
import Definitions.hex_eb.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PinsOfClosedSubgroupPadicCharacterInv
import Definitions.hex_a0.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ProjPermOfLiftEquiv
import Definitions.hex_c9.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExactBaseIntegralToComplex
import Definitions.hex_a3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExactCOfOfExactBase
import Definitions.hex_5c.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PermSplitFinSucc
import Definitions.hex_e8.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AltChainOfPermSplit
import Definitions.hex_a4.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RepHomAlternatingSumEqZero
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicRepDimensionBounded
import Definitions.hex_ea.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicRepBoundedOfDegreeBounded
import Definitions.hex_df.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicRepBoundedOfSubgroupBounded
import Definitions.hex_c3.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CoindRetractOfFiniteIndex
import Definitions.hex_c2.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicRepBoundedOverOfSumBoundCoindRetract
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicRepBoundedCommOfBoundedEquiv
import Definitions.hex_49.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BoundedComplexOfBoundedSimplicialComplex
import Definitions.hex_1f.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FixedOrbitsFiniteRepresentatives
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicBaseChangeRealPart
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicRealPartInvariant
import Definitions.hex_99.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GoodRealFormOfRealPartOfRealInvolution
import Definitions.hex_e3.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RealStructureActionOfRealInvolution
import Definitions.hex_c0.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RealSpanOfGoodRealForm
import Definitions.hex_1c.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MinimalOrbitRepresentatives
import Definitions.hex_9f.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MinimalVectorStabilizerProperty
import Definitions.hex_78.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbReOfMinimalVectorStabilizer
import Definitions.hex_eb.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BddFixOfBoundedComplex
import Definitions.hex_46.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCMExtension
import Definitions.hex_e8.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCMIntegralOfExistsCM
import Definitions.hex_f0.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BuildingFixedPointsEquiv
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_BddArith
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_9f.hex_c1.Thm_UpperTheory_Reformulated_B_Qe19_pins_of_closed_subgroup_padic_character_inv
import Theorems.hex_25.hex_35.Thm_UpperTheory_adelicBaseChange_realPart
import Theorems.hex_1e.hex_a3.Thm_UpperTheory_adelic_realPart_invariant
import Theorems.hex_3a.hex_89.Thm_UpperTheory_adelic_rep_bounded_comm_of_bounded_equiv
import Theorems.hex_2a.hex_b5.Thm_UpperTheory_adelic_rep_bounded_of_degree_bounded
import Theorems.hex_06.hex_f5.Thm_UpperTheory_adelic_rep_bounded_of_subgroup_bounded
import Theorems.hex_d4.hex_36.Thm_UpperTheory_adelic_rep_bounded_over_of_sum_bound_coind_retract
import Theorems.hex_91.hex_75.Thm_UpperTheory_adelic_rep_dimension_bounded
import Theorems.hex_1a.hex_bc.Thm_UpperTheory_altChain_of_permSplit
import Theorems.hex_25.hex_a6.Thm_UpperTheory_bddFix_of_bounded_complex
import Theorems.hex_aa.hex_63.Thm_UpperTheory_bounded_complex_of_bounded_simplicial_complex
import Theorems.hex_6c.hex_d6.Thm_UpperTheory_building_fixed_points_equiv
import Theorems.hex_f9.hex_be.Thm_UpperTheory_cohomology_bounded_equiv
import Theorems.hex_1f.hex_26.Thm_UpperTheory_cohomology_rank_eq_homology_rank
import Theorems.hex_6d.hex_92.Thm_UpperTheory_cohomology_sum_bound
import Theorems.hex_81.hex_f6.Thm_UpperTheory_coind_retract_of_finite_index
import Theorems.hex_1b.hex_14.Thm_UpperTheory_exactBase_integral_to_complex
import Theorems.hex_04.hex_d5.Thm_UpperTheory_exactCOf_of_exactBase
import Theorems.hex_b1.hex_45.Thm_UpperTheory_exists_CM_extension
import Theorems.hex_94.hex_05.Thm_UpperTheory_exists_CM_integral_of_exists_CM
import Theorems.hex_08.hex_0f.Thm_UpperTheory_ext_vanishing_of_resolution_endo
import Theorems.hex_91.hex_f2.Thm_UpperTheory_fixedOrbits_finite_representatives
import Theorems.hex_50.hex_e5.Thm_UpperTheory_good_real_form_of_real_part_of_real_involution
import Theorems.hex_19.hex_39.Thm_UpperTheory_minimal_orbit_representatives
import Theorems.hex_11.hex_39.Thm_UpperTheory_minimal_vector_stabilizer_property
import Theorems.hex_43.hex_28.Thm_UpperTheory_orbRe_of_minimal_vector_stabilizer
import Theorems.hex_9a.hex_41.Thm_UpperTheory_perm_split_fin_succ
import Theorems.hex_90.hex_9a.Thm_UpperTheory_permutation_module_homology_rank
import Theorems.hex_c2.hex_7a.Thm_UpperTheory_pins_of_closed_subgroup_padic_character_inv
import Theorems.hex_62.hex_0a.Thm_UpperTheory_projPerm_of_liftEquiv
import Theorems.hex_d7.hex_3a.Thm_UpperTheory_rankCohHom_of_rankHomology
import Theorems.hex_55.hex_10.Thm_UpperTheory_real_span_of_good_real_form
import Theorems.hex_cf.hex_ed.Thm_UpperTheory_real_structure_action_of_real_involution
import Theorems.hex_12.hex_d3.Thm_UpperTheory_repResolution_exists
import Theorems.hex_fc.hex_80.Thm_UpperTheory_rep_hom_alternating_sum_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
open CategoryTheory UpperTheory.V.Af.BA in
private theorem UpperTheory.V.Af.bddArith_cx : BddCx := by
  intro Γ I _ _ K hx ho hs
  obtain ⟨hst, D, hD⟩ := UpperTheory.adelic_rep_dimension_bounded Γ I K (ho 1) hs
  obtain ⟨h0, h1, h2⟩ := UpperTheory.exactCOf_of_exactBase UpperTheory.exactBase_integral_to_complex Γ I K hx
  obtain ⟨P, hP, he⟩ := UpperTheory.repResolution_exists Γ (fun p => PC Γ (K.Tup p)) K.d (augC Γ (K.Tup 0))
    (fun p => UpperTheory.projPerm_of_liftEquiv UpperTheory.pins_of_closed_subgroup_padic_character_inv Γ _ (hst p)) h0 h1 h2
  obtain ⟨a0, aD⟩ := UpperTheory.rep_hom_alternating_sum_eq_zero Γ I K
  obtain ⟨e, he1, he2⟩ := he K.alt (by rw [a0, Category.id_comp]) (UpperTheory.altChain_of_permSplit UpperTheory.perm_split_fin_succ Γ I K)
  refine UpperTheory.adelic_rep_bounded_of_degree_bounded Γ (fun q => ?_) ⟨D, fun q hq A => UpperTheory.ext_vanishing_of_resolution_endo Γ P e he1 q (he2 q (aD q (hD q hq))) A⟩
  obtain ⟨c, hc⟩ := UpperTheory.permutation_module_homology_rank Γ _ (ho q)
  exact ⟨c, fun A => (UpperTheory.rankCohHom_of_rankHomology UpperTheory.cohomology_rank_eq_homology_rank Γ P q _ (hP q) A).trans (hc A)⟩
open UpperTheory.V.Af.BA in
private theorem UpperTheory.V.Af.bddArith_fix : BddFix :=
  have hg : GoodRe := UpperTheory.good_real_form_of_real_part_of_real_involution UpperTheory.adelicBaseChange_realPart UpperTheory.adelic_realPart_invariant
  have ha : ActRe := UpperTheory.real_structure_action_of_real_involution UpperTheory.adelic_realPart_invariant
  have hs : SpanRe := UpperTheory.real_span_of_good_real_form UpperTheory.adelicBaseChange_realPart UpperTheory.adelic_realPart_invariant hg
  UpperTheory.bddFix_of_bounded_complex UpperTheory.V.Af.bddArith_cx hg ha hs
    (UpperTheory.orbRe_of_minimal_vector_stabilizer UpperTheory.fixedOrbits_finite_representatives UpperTheory.adelic_realPart_invariant ha hs UpperTheory.minimal_orbit_representatives UpperTheory.minimal_vector_stabilizer_property) UpperTheory.minimal_vector_stabilizer_property
end

set_option autoImplicit false
open NumberField
namespace UpperTheory.V.Af
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F], (IsTotallyComplex F ∨ IsTotallyReal F) → ∀ (n : ℕ) (Γ : Subgroup (GL (Fin n) F)), Subgroup.Commensurable Γ (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (𝓞 F) F)).range → UpperTheory.V.Af.CohB.Bdd ↥Γ := by
  intro F _ _ hF n Γ hΓ
  have hO : UpperTheory.V.Af.CohB.Bdd (GL (Fin n) (𝓞 F)) := by
    rcases hF with hF | hF
    · exact UpperTheory.bounded_complex_of_bounded_simplicial_complex UpperTheory.V.Af.bddArith_cx F n
    · obtain ⟨L, _, _, _, i, σ, hσ, hi, hf⟩ := UpperTheory.exists_CM_integral_of_exists_CM UpperTheory.exists_CM_extension F
      exact UpperTheory.cohomology_bounded_equiv _ _ (UpperTheory.building_fixed_points_equiv _ _ i σ n hi hf) (UpperTheory.V.Af.bddArith_fix L n σ hσ)
  have hinj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (𝓞 F) F)) := by
    intro g k e
    refine Units.ext (Matrix.ext fun a b => ?_)
    exact RingOfIntegers.coe_injective (congrArg (fun u : GL (Fin n) F => (u : Matrix (Fin n) (Fin n) F) a b) e)
  exact UpperTheory.adelic_rep_bounded_comm_of_bounded_equiv UpperTheory.cohomology_bounded_equiv UpperTheory.adelic_rep_bounded_of_subgroup_bounded (UpperTheory.adelic_rep_bounded_over_of_sum_bound_coind_retract UpperTheory.cohomology_sum_bound UpperTheory.coind_retract_of_finite_index) _ Γ _ hΓ
    (UpperTheory.cohomology_bounded_equiv _ _ ⟨MonoidHom.ofInjective hinj⟩ hO)
end UpperTheory.V.Af
