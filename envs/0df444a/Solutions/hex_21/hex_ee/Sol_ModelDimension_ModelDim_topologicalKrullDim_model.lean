-- Prove2me | solution 1 for ModelDimension.ModelDim.topologicalKrullDim_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:00:51.504302+00:00
-- url     : https://prove2.me/submissions/f916c6b0-08b1-4c1d-95c2-21d4f6a2088d

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_ee.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimConeImageOfBirationalLinearSystem
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_32.hex_b0.Def_CompanionTheory_AutomorphicTheory_KrullDimension_TopologicalKrullDimModel
import Theorems.hex_19.hex_7f.Thm_ModelDimension_ModelDim_ringKrullDim_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_58.hex_35.Thm_GlobalTheory_SheafLES_res_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_bc.hex_46.Thm_GlobalTheory_topologicalKrullDim_le_of_forall_exists_isOpen
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open CategoryTheory AlgebraicGeometry MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompHt
open ModelDimension ModelDimension.ModelDim
namespace ModelDimension.ModelDim
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [CharZero Ω] [Algebra o Ω]
    (ho : Algebra.FiniteType ℤ o) (M : GlobalTheory.ZH.RatModel o Ω) {d : ℕ} (hd : Algebra.trdeg ℤ Ω = d) :
    topologicalKrullDim M.Z = (d + 1 : ℕ) := by
  have := M.lft
  have : LocallyOfFiniteType (spMap (Int.castRingHom o)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 ho)
  let t : M.Z ⟶ Sp ℤ := M.s ≫ spMap (Int.castRingHom o)
  have ht : LocallyOfFiniteType t := inferInstance
  have key (U : M.Z.Opens) (hU : IsAffineOpen U) (hne : (U : Set M.Z).Nonempty) :
      topologicalKrullDim (U : Set M.Z) = (d + 1 : ℕ) := by
    have h1 : (t.appLE ⊤ U le_top).hom.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType t ht ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
    have e : (t.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of ℤ)).inv.hom =
      algebraMap ℤ Γ(M.Z, U) := RingHom.ext_int _ _
    rw [← RingHom.finiteType_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of ℤ)).inv, e,
      RingHom.finiteType_algebraMap] at h1
    refine ((GlobalTheory.topologicalKrullDim_eq_of_isEmbedding hU.fromSpec.isOpenEmbedding.isEmbedding
      hU.range_fromSpec).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Γ(M.Z, U)))).trans ?_
    refine ringKrullDim_eq (M.res U hne) (M.res_injective U hne) (fun x => ?_) h1 hd
    obtain ⟨a, b, -, h⟩ := GlobalTheory.ZH.RatModel.exists_eq_div hU hne x
    exact ⟨a, b, by rw [M.res_apply, M.res_apply]; exact h⟩
  apply le_antisymm
  · refine GlobalTheory.topologicalKrullDim_le_of_forall_exists_isOpen fun x => ?_
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
    exact ⟨U, U.isOpen, hx, (key U hU ⟨x, hx⟩).le⟩
  · obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := genericPoint M.Z) trivial
    rw [← key U hU ⟨_, hx⟩]
    exact topologicalKrullDim_subspace_le _ _
end ModelDimension.ModelDim
