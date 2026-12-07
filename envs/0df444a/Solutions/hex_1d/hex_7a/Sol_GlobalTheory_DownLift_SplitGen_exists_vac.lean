-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.exists_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:40.672658+00:00
-- url     : https://prove2.me/submissions/05ac7f98-6cc6-4320-98d4-f919c43fc495

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_8b.hex_7b.Thm_GlobalTheory_DownLift_SplitGen_isHalf_place_left
import Theorems.hex_d6.hex_5e.Thm_GlobalTheory_DownLift_SplitGen_isHalf_place_right
import Theorems.hex_9e.hex_c2.Thm_GlobalTheory_DownLift_SplitGen_theta_heis
import Theorems.hex_3e.hex_b5.Thm_GlobalTheory_DownLift_SplitGen_theta_of_mem_locSpan
import Theorems.hex_6b.hex_f8.Thm_GlobalTheory_DownLift_SplitGen_self_mem_locSpan
import Theorems.hex_a9.hex_fa.Thm_GlobalTheory_DownLift_SplitGen_heis_mem_locSpan
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_DownLift_SplitGen_lat_facts
import Theorems.hex_c7.hex_69.Thm_GlobalTheory_DownLift_SplitGen_psi_flip
import Theorems.hex_bf.hex_76.Thm_GlobalTheory_DownLift_SplitGen_exists_dual_up
import Theorems.hex_17.hex_8a.Thm_GlobalTheory_DownLift_SplitGen_reps_up
import Theorems.hex_6a.hex_93.Thm_GlobalTheory_DownLift_SplitGen_reps_lat
import Theorems.hex_de.hex_b9.Thm_GlobalTheory_DownLift_SplitGen_level_down
import Theorems.hex_9e.hex_77.Thm_GlobalTheory_DownLift_SplitGen_sum_up
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_94.hex_9c.Thm_GlobalTheory_DownLift_GenFinite_theta_smul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_SplitLinear_Law_congr
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_7f.hex_a2.Thm_GlobalTheory_SplitScalar_half_fin
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_12.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_zero
import Theorems.hex_29.hex_64.Thm_GlobalTheory_SplitScalar_psi_skew_ne
import Theorems.hex_24.hex_ec.Thm_GlobalTheory_SplitScalar_sum_reps_invariant
import Theorems.hex_ab.hex_e6.Thm_GlobalTheory_WeilChange_heisO_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitScalar
namespace GlobalTheory.DownLift.SplitGen
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (he : IsSplitIdem D e) {h : WO S T → ℂ} (hh : IsThetaFunO ψ S T h) :
    ∃ φ ∈ locSpan ψ S T e h, HalfVac ψ S T e φ ∧ ∀ ℓ, InvForm ψ S T e ℓ → ℓ φ = ℓ h := by
  obtain ⟨k, hk, hfix⟩ := level_down hψ hh
  obtain ⟨R', hR', hRu'⟩ := reps_up (S := S) (T := T) hψ he hk
  obtain ⟨R, hR, hRu⟩ := reps_lat (S := S) (T := T) hψ he hk
  obtain ⟨t1, t2, t3, t4⟩ := sum_up hψ he hk hR' hRu' hh fun u hu _ => hfix u hu
  have m1 : (∑ u ∈ R', heisO ψ S T u h) ∈ locSpan ψ S T e h := Submodule.sum_mem _ fun u hu =>
    heis_mem_locSpan (self_mem_locSpan h) (isHalf_place_right he (hR' u hu).2)
  generalize (∑ u ∈ R', heisO ψ S T u h) = g at t1 t2 t3 t4 m1
  have m2 : (∑ u ∈ R, heisO ψ S T u g) ∈ locSpan ψ S T e h := Submodule.sum_mem _ fun u hu =>
    heis_mem_locSpan m1 (isHalf_place_left he (hR u hu).2)
  have hc : (R'.card : ℂ) ≠ 0 := by
    obtain ⟨v, hv, -⟩ := hRu' 0 (zero_mem _) (isHalf_zero _)
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨v, hv.1⟩)
  refine ⟨(R'.card : ℂ)⁻¹ • ∑ u ∈ R, heisO ψ S T u g, Submodule.smul_mem _ _ m2,
    ⟨theta_smul _ (theta_of_mem_locSpan hψ he hh m2), fun a ha ha' => ?_⟩, fun ℓ hℓ => ?_⟩
  · rw [heisO_smul]
    congr 1
    rcases ha' with ha' | ha'
    · exact sum_reps_invariant he hR hRu (fun d hd _ hd' => t3 d hd hd') ha ha'
    · rw [heisO_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [heisO_comm, psi_flip ((lat_facts hψ S T he).2.1 u (hR u hu).1 (hR u hu).2 a ha ha'), one_smul,
        t2 a (nsmul_mem ha k) ha']
  · obtain ⟨v₀, ⟨hv₀, hv₀'⟩, hu₀⟩ := hRu 0 (zero_mem _) (isHalf_zero _)
    rw [zero_sub, neg_mem_iff] at hv₀'
    rw [map_smul, map_sum, Finset.sum_eq_single_of_mem v₀ hv₀, t3 v₀ hv₀' (hR _ hv₀).2, t4 ℓ hℓ, smul_eq_mul,
      inv_mul_cancel_left₀ hc]
    intro u hu hne
    obtain ⟨y, hy, hy', hψy⟩ := exists_dual_up hψ he hk
      (fun hd => hne (hu₀ u ⟨hu, by rwa [zero_sub, neg_mem_iff]⟩)) (hR u hu).2
    have h2 := hℓ y hy' _ (theta_heis hψ t1 (half_fin he (hR u hu).2))
    rw [heisO_comm, t2 y hy hy', map_smul, smul_eq_mul] at h2
    by_contra h0
    exact psi_skew_ne hψy (mul_right_cancel₀ h0 (by rw [h2, one_mul]))
end GlobalTheory.DownLift.SplitGen
