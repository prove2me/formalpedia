-- Prove2me | solution 1 for GlobalTheory.AlphaPair.eq_one_of_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:41.680017+00:00
-- url     : https://prove2.me/submissions/0b41e997-b2e8-42bf-937d-09f6d438329c

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
import Definitions.hex_72.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationTriplesCompleteDVRTorsion
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_88.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueFrameSer
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_f9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOneStatement
import Definitions.hex_aa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqOneOfTangentVectorEqOneStatement
import Definitions.hex_11.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootTorusPointNilpotentAugmentedExtStatement
import Definitions.hex_6e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPHomomorphismCubicalWeilTrivialRationalTorsStatement
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubicalWeilTrivialOfLocalArtinianPointsStatement
import Definitions.hex_58.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIsTorusExtensionOnPointsModIdealStatement
import Definitions.hex_c6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AbelianPartProjectionRespectsOrthogonalityStatement
import Definitions.hex_4c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtensionSplitSpecialFibrePointStatement
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsTorusExtensionPointsPullbackFieldPointStatement
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralFramedPointModelPolarisedGenericFibreStatement
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFormalChartPointNilpotentCoordinatesStatement
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalChartPointsOverFieldPointStatement
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FramePartialLawsNilpotentCoordinatesStatement
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirectionStatement
import Definitions.hex_8a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsAlgClosedResidueFieldValuedFieldStatement
import Definitions.hex_3c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsRingHomValuationRingOfEmbOKStatement
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DegenerateDirectionOfNotNondegenerateStatement
import Definitions.hex_f8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionNondegenerateModMaximalIdealIntegralC
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_AlphaPair_eps_pow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_05.hex_bc.Thm_GlobalTheory_T_alphaP_multiplicativeCharacter_eq_one
import Theorems.hex_9f.hex_ea.Thm_GlobalTheory_T_eq_one_of_tangent_vector_eq_one
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair
variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {S S' : Scheme.{0}} {s : Sp Ω ⟶ S} {s' : Sp Ω ⟶ S'}
  {G : Over S} [GrpObj G] {B : Over S'} [GrpObj B] {X : Type} [AddCommGroup X] {τ : PtHom s s' G B} {io : TorHom s G X}
namespace GlobalTheory.AlphaPair
theorem _root_.solution (h : IsTorExt s s' G B X τ io) {g : Fam s G} (hg : IsAlpha p s G g)
    (h1 : τ _ (g (DualNumber Ω) DualNumber.eps) = 1) : g (DualNumber Ω) DualNumber.eps = 1 := by
  classical
  have h2 := GlobalTheory.T.eq_one_of_tangent_vector_eq_one Ω p S' s' B _ (hg.map h) h1
  have h3 : ∀ (A : Type) [CommRing A] [Algebra Ω A] (a : A), ∃ χ, a ^ p = 0 → io A χ = g A a := fun A _ _ a => by
    by_cases ha : a ^ p = 0
    · obtain ⟨χ, hχ⟩ := (h.2.2.2.1 A _).1 (h2 A a ha)
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨1, fun k => absurd k ha⟩
  choose χ hχ using h3
  have h4 : χ (DualNumber Ω) DualNumber.eps = 1 := MonoidHom.ext fun x =>
    GlobalTheory.T.alphaP_multiplicativeCharacter_eq_one Ω p (fun A _ _ a => χ A a x) (fun A A' _ _ _ _ f a ha => by
      have ha' : f a ^ p = 0 := by rw [← map_pow, ha, map_zero]
      have : χ A' (f a) = (Units.map (f : A →* A')).comp (χ A a) :=
        h.2.2.1 A' (by rw [hχ A' _ ha', h.2.1, hχ A a ha, hg.1 A A' f a ha])
      exact DFunLike.congr_fun this x) (fun A _ _ a a' ha ha' => by
      have hs : (a + a') ^ p = 0 := by
        rcases subsingleton_or_nontrivial A with _ | _
        · exact Subsingleton.elim _ _
        · have := charP_of_injective_algebraMap (algebraMap Ω A).injective p
          rw [add_pow_char, ha, ha', add_zero]
      have : χ A (a + a') = χ A a * χ A a' :=
        h.2.2.1 A (by rw [map_mul, hχ A _ hs, hχ A a ha, hχ A a' ha', hg.2 A a a' ha ha'])
      exact DFunLike.congr_fun this x) _ _ eps_pow
  rw [← hχ _ _ eps_pow, h4, map_one]
end GlobalTheory.AlphaPair
