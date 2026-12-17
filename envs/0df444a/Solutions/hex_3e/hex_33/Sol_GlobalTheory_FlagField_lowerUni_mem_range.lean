-- Prove2me | solution 1 for GlobalTheory.FlagField.lowerUni_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:31:28.979729+00:00
-- url     : https://prove2.me/submissions/49a1bd80-65a6-4e25-871d-e3e079cfdbb7

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenAction
import Definitions.hex_51.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameConjugateFieldsAgree
import Theorems.hex_c7.hex_c1.Thm_GlobalTheory_FlagField_lowerUni_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.FlagGen
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagField
open Matrix
namespace GlobalTheory.FlagField
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (C : Matrix (Fin n) (Fin n) Ω) (h : (M.map (algebraMap F Ω) * C).IsLowerTriangular)
    (d : ∀ i, (M.map (algebraMap F Ω) * C) i i = 1) (hC : C.IsUpperTriangular) (j i : Fin n) :
    (M.map (algebraMap F Ω) * C) j i ∈ Set.range (algebraMap F Ω) := by
  obtain ⟨π, hπ⟩ : ∃ π : Ω →ₗ[F] F, π ∘ₗ Algebra.linearMap F Ω = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap F Ω).injective)
  have hπa : ∀ a : F, π (algebraMap F Ω a) = a := fun a => LinearMap.congr_fun hπ a
  set A := M.map (algebraMap F Ω)
  set C' : Matrix (Fin n) (Fin n) Ω := fun a b => algebraMap F Ω (π (C a b))
  have key : A * C' = fun a b => algebraMap F Ω (π ((A * C) a b)) := by
    ext a b
    show ∑ l, algebraMap F Ω (M a l) * algebraMap F Ω (π (C l b)) =
      algebraMap F Ω (π (∑ l, algebraMap F Ω (M a l) * C l b))
    rw [map_sum π, map_sum (algebraMap F Ω)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Algebra.smul_def (M a l) (C l b), map_smul, smul_eq_mul, map_mul]
  have hC' : C'.IsUpperTriangular := fun a b hab => by
    show algebraMap F Ω (π (C a b)) = 0
    rw [hC hab, map_zero, map_zero]
  have h' : (A * C').IsLowerTriangular := fun a b hab => by
    rw [key]
    show algebraMap F Ω (π ((A * C) a b)) = 0
    rw [h hab, map_zero, map_zero]
  have d' : ∀ i, (A * C') i i = 1 := fun i => by
    rw [key]
    show algebraMap F Ω (π ((A * C) i i)) = 1
    rw [d i, ← map_one (algebraMap F Ω), hπa, map_one]
  have e := lowerUni_eq A C C' h h' d d' hC hC'
  rw [e, key]
  exact ⟨_, rfl⟩
end GlobalTheory.FlagField
