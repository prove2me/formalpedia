-- Prove2me | solution 1 for GlobalTheory.ArchGlueMat.exists_unitary_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:28:30.909295+00:00
-- url     : https://prove2.me/submissions/5b570625-a887-4f92-b777-9063fa185ce1

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_2f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConj
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluation
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplex
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_1a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitaryApproximation
import Theorems.hex_26.hex_8e.Thm_GlobalTheory_ArchGlueMat_at_add
import Theorems.hex_be.hex_ed.Thm_GlobalTheory_ArchGlueMat_at_mul_left
import Theorems.hex_5d.hex_57.Thm_GlobalTheory_ArchGlueMat_at_mul_right
import Theorems.hex_82.hex_50.Thm_GlobalTheory_ArchGlueMat_at_transpose
import Theorems.hex_28.hex_6e.Thm_GlobalTheory_ArchGlueMat_at_map_cA
import Theorems.hex_9b.hex_9d.Thm_GlobalTheory_ArchGlueMat_eq_zero_of_at
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_d4.hex_3f.Thm_GlobalTheory_ArchMatCoords_existsUnique_at_map_piInf
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_63.hex_ea.Thm_GlobalTheory_RealLift_OneParam_at_add
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_RealLift_OneParam_at_map_cA
import Theorems.hex_5b.hex_95.Thm_GlobalTheory_RealLift_OneParam_at_mul_left
import Theorems.hex_0e.hex_8f.Thm_GlobalTheory_RealLift_OneParam_at_mul_right
import Theorems.hex_fc.hex_fd.Thm_GlobalTheory_RealLift_OneParam_at_transpose
import Theorems.hex_00.hex_78.Thm_GlobalTheory_RealLift_OneParam_eq_zero_of_at
import Theorems.hex_34.hex_15.Thm_GlobalTheory_RealPlaceConj_piInf_cA_eq_star
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_d9.hex_df.Thm_GlobalTheory_ThK_PlaneEv_incM_map_piInf_emb
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchGlueMat
namespace GlobalTheory.ArchGlueMat
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (τ : ∀ w : InfinitePlace F, EmbOver E w) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (k k' : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ), IsCMExt F E σ → (∀ w, k w * k' w = 1) → (∀ w, (k w)ᵀ * J.map (τ w).1 * (k w).map star = J.map (τ w).1) → ∃ K : UA σ J, At (evI F) (mat K - 1) ∧ ∀ w, (mat K).map (piInf (τ w)) = k w := by
  intro F E _ _ _ _ _ σ τ n J k k' hCM hkk' hk
  obtain ⟨u, hu, -⟩ := GlobalTheory.ArchMatCoords.existsUnique_at_map_piInf σ τ hCM (fun w => k w - 1)
  obtain ⟨u', hu', -⟩ := GlobalTheory.ArchMatCoords.existsUnique_at_map_piInf σ τ hCM (fun w => k' w - 1)
  set K : Matrix (Fin n) (Fin n) (AE F E) := 1 + u with hKdef
  set K' : Matrix (Fin n) (Fin n) (AE F E) := 1 + u' with hK'def
  have hKw : ∀ w, K.map (piInf (τ w)) = k w := fun w => by
    rw [hKdef, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), hu.2 w]; abel
  have hK'w : ∀ w, K'.map (piInf (τ w)) = k' w := fun w => by
    rw [hK'def, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), hu'.2 w]; abel
  have hmul : K * K' = 1 := by
    have e : K * K' - 1 = u + u' + u * u' := by rw [hKdef, hK'def]; noncomm_ring
    have hz : K * K' - 1 = 0 := by
      refine eq_zero_of_at hCM τ ?_ ?_
      · rw [e]; exact at_add (at_add hu.1 hu'.1) (at_mul_left hu.1 _)
      · intro w
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hKw, hK'w, hkk', Matrix.map_one _ (map_zero _) (map_one _), sub_self]
    exact sub_eq_zero.1 hz
  have hmul' : K' * K = 1 := mul_eq_one_comm.1 hmul
  have hunit : Kᵀ * incM F J * K.map (cA σ) = incM F J := by
    have e : Kᵀ * incM F J * K.map (cA σ) - incM F J =
        uᵀ * incM F J + incM F J * u.map (cA σ) + uᵀ * incM F J * u.map (cA σ) := by
      rw [hKdef, Matrix.transpose_add, Matrix.transpose_one, Matrix.map_add _ (map_add _),
        Matrix.map_one _ (map_zero _) (map_one _)]
      noncomm_ring
    have hz : Kᵀ * incM F J * K.map (cA σ) - incM F J = 0 := by
      refine eq_zero_of_at hCM τ ?_ ?_
      · rw [e]
        exact at_add (at_add (at_mul_left (at_transpose hu.1) _) (at_mul_right _ (at_map_cA σ hu.1)))
          (at_mul_right _ (at_map_cA σ hu.1))
      · intro w
        have hc : (K.map (cA σ)).map (piInf (τ w)) = (k w).map star := by
          rw [← hKw w, Matrix.map_map, Matrix.map_map]
          congr 1
          funext z
          exact GlobalTheory.RealPlaceConj.piInf_cA_eq_star F E σ hCM w (τ w) z
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hc, Matrix.transpose_map, hKw,
          GlobalTheory.ThK.PlaneEv.incM_map_piInf_emb, hk w, sub_self]
    exact sub_eq_zero.1 hz
  let g : GL (Fin n) (AE F E) := ⟨K, K', hmul, hmul'⟩
  have hg : g ∈ UG (cA σ) (incM F J) := hunit
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · show At (evI F) (K - 1)
    rw [hKdef, add_sub_cancel_left]; exact hu.1
  · intro w
    exact hKw w
end GlobalTheory.ArchGlueMat
