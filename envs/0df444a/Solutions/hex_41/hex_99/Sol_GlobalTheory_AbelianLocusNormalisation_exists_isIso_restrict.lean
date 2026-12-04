-- Prove2me | solution 1 for GlobalTheory.AbelianLocusNormalisation.exists_isIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:04:17.470756+00:00
-- url     : https://prove2.me/submissions/9a09ed34-9fdb-45f1-ae02-fedee43ec489

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_07.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmplePrincipalOfGenericFibreDvrStatement
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverBaseChangeOfProperQuasiProjectiveStatement
import Definitions.hex_75.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfPolarisedAtEveryPointStatement
import Definitions.hex_fa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KernelTrivialOfEveryPointCoveredStatement
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullLevelObjectOfCoveringPullbacksStatement
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionLevelExtendsFromDenseOpenNormalStatement
import Definitions.hex_f9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoNearNormalPointOfFiniteBirationalStatement
import Definitions.hex_75.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjectOfGenericFibreDvrStatement
import Definitions.hex_5e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullLevelObjectPullbackExistsAndFullStatement
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullbackStatement
import Definitions.hex_1c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AmpleDeterminantFramesPullbackOfIsAffineHomStatement
import Definitions.hex_17.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProperOfCompleteDVRLiftGenericStatement
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_69.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfCommonGenericFibre
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusOpenFamilyOverLevel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.AbelianLocusNormalisation
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.AbelianLocusNormalisation
theorem _root_.solution {U M : Scheme.{0}} (u : U ⟶ M) (T : M → Prop)
    (h : ∀ x, T x → ∃ V : M.Opens, x ∈ V ∧ IsIso (u ∣_ V)) : ∃ W : M.Opens, (∀ x, T x → x ∈ W) ∧ IsIso (u ∣_ W) := by
  let W : M.Opens := ⨆ V : {V : M.Opens // IsIso (u ∣_ V)}, V.1
  refine ⟨W, fun x hx => ?_, ?_⟩
  · obtain ⟨V, a, b⟩ := h x hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, b⟩, a⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun V : {V : M.Opens // IsIso (u ∣_ V)} => W.ι ⁻¹ᵁ V.1) ?_ fun V => ?_
  · rw [← Scheme.Hom.preimage_iSup]
    exact W.ι_preimage_self
  · have e : W.ι ''ᵁ (W.ι ⁻¹ᵁ V.1) = V.1 := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 (le_iSup (fun V : {V : M.Opens // IsIso (u ∣_ V)} => V.1) V)
    refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict u W (W.ι ⁻¹ᵁ V.1))).2 ?_
    rw [e]
    exact V.2
end GlobalTheory.AbelianLocusNormalisation
