-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormFib.exists_map_eq_smul_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:22.208006+00:00
-- url     : https://prove2.me/submissions/61773b9a-9964-4944-ae3c-95220e6f46d6

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
import Theorems.hex_c7.hex_43.Thm_GlobalTheory_CompanionTheory_NormFib_isHaarMeasure_comap_subtype
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormFib
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A]
  [BorelSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B]
  [BorelSpace B] [LocallyCompactSpace B] [SecondCountableTopology B]
namespace GlobalTheory.CompanionTheory.NormFib
theorem _root_.solution (N : A →* B) (hp : IsProperMap N)
    (ho : IsOpen (N.range : Set B)) (μ : Measure A) [μ.IsHaarMeasure] (ν : Measure B)
    [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ Measure.map N μ = c • ν.restrict (N.range : Set B) := by
  have hemb : MeasurableEmbedding (Subtype.val : N.range → B) :=
    MeasurableEmbedding.subtype_coe ho.measurableSet
  haveI : LocallyCompactSpace N.range := ho.locallyCompactSpace
  haveI : SecondCountableTopology N.range :=
    TopologicalSpace.Subtype.secondCountableTopology (N.range : Set B)
  have hc : Continuous N.rangeRestrict := hp.continuous.subtype_mk _
  have ht : Filter.Tendsto N.rangeRestrict (Filter.cocompact A) (Filter.cocompact N.range) := by
    refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun K hK => ?_
    refine ⟨N ⁻¹' (Subtype.val '' K), hp.isCompact_preimage (hK.image continuous_subtype_val), ?_⟩
    intro x hx hxK
    exact hx ⟨_, hxK, rfl⟩
  haveI : (Measure.map N.rangeRestrict μ).IsHaarMeasure :=
    Measure.isHaarMeasure_map μ N.rangeRestrict hc N.rangeRestrict_surjective ht
  haveI : (Measure.comap (Subtype.val : N.range → B) ν).IsHaarMeasure :=
    isHaarMeasure_comap_subtype ho ν
  refine ⟨Measure.haarScalarFactor (Measure.map N.rangeRestrict μ)
    (Measure.comap (Subtype.val : N.range → B) ν),
    Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  have h := Measure.isMulLeftInvariant_eq_smul (Measure.map N.rangeRestrict μ)
    (Measure.comap (Subtype.val : N.range → B) ν)
  have e : Measure.map N μ = Measure.map Subtype.val (Measure.map N.rangeRestrict μ) := by
    rw [Measure.map_map measurable_subtype_coe hc.measurable]
    rfl
  rw [e]
  conv_lhs => rw [h]
  rw [Measure.map_smul, hemb.map_comap, Subtype.range_coe]
end GlobalTheory.CompanionTheory.NormFib
