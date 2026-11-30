-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.satPowNonvan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:45.762131+00:00
-- url     : https://prove2.me/submissions/99c35c09-ab41-4a64-aae2-cb96607fdfe6

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_a5.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecompositionStatement
import Definitions.hex_5d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreasesStatement
import Definitions.hex_2e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorizationStatement
import Definitions.hex_a1.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriIndexFiniteStatement
import Definitions.hex_96.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantConjugateUnipotentMemStatement
import Definitions.hex_b9.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetRepsOfFactorizationStatement
import Definitions.hex_f0.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalZeroOfInjectivePowerStatement
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckePowerCosetFormulaStatement
import Definitions.hex_33.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatakePowerNonvanishing
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_CompanionTheory_SatPow_aOp_rightInv
import Theorems.hex_4f.hex_44.Thm_GlobalTheory_CompanionTheory_SatPow_abs_main
import Theorems.hex_57.hex_9a.Thm_GlobalTheory_CompanionTheory_SatPow_aOp_inj
import Theorems.hex_9c.hex_8f.Thm_GlobalTheory_CompanionTheory_SatPow_finiteDimensional_iwFix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_7d.hex_0f.Thm_Formalism_UG_Final_SatakeInert
import Theorems.hex_fd.hex_78.Thm_Formalism_UG_Final_SphericalExistsU
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_0c.hex_00.Thm_GlobalTheory_CompanionTheory_KUFactsU_iwU_le_KU
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_80.hex_8f.Thm_GlobalTheory_LFun_chiDeltaU_one
import Theorems.hex_c9.hex_57.Thm_GlobalTheory_LFun_isBorelU_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_02.hex_ae.Thm_GlobalTheory_T_coset_reps_of_factorization
import Theorems.hex_ff.hex_1f.Thm_GlobalTheory_T_dominant_conjugate_unipotent_mem
import Theorems.hex_28.hex_b4.Thm_GlobalTheory_T_unitary_iwahori_factorization
import Theorems.hex_18.hex_bd.Thm_GlobalTheory_T_unitary_iwahori_index_finite
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow
namespace GlobalTheory.CompanionTheory.SatPow
theorem _root_.solution : PositivityTheory.SphericalProduct.SatPowNonvan := by
  intro L _ _ _ ϖ σ q n hU α t htD htS j₀
  have hσ := hU.1
  have hσv := hU.2.1
  have hq2 : 2 ≤ q := hU.2.2.2.2.2.1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hα : ∀ i, (fun i => (α i : ℂ)) i ≠ 0 := fun i => (α i).ne_zero
  obtain ⟨hKI, hYI⟩ := GlobalTheory.T.unitary_iwahori_index_finite L ϖ σ q n hU
  obtain ⟨R, h1R, hRP, hR⟩ := GlobalTheory.T.coset_reps_of_factorization (GU σ n) (IwU σ n) t (fun u => u ∈ IwU σ n ∧ IsUnipU u)
    ⟨one_mem _, isBorelU_one, fun i => by simp⟩ (hYI t) (fun i hi => by
      obtain ⟨u, hu, hu', y, hy, hy', e⟩ := GlobalTheory.T.unitary_iwahori_factorization L σ n hσ hσv t htD htS i hi
      exact ⟨u, hu, ⟨hu, hu'⟩, y, hy, hy', e⟩)
  have hRI : ∀ r ∈ R, r ∈ IwU σ n := fun r hr => (hRP r hr).1
  have hRt : ∀ r ∈ R, ∀ k : ℕ, t ^ k * r * (t ^ k)⁻¹ ∈ KU σ n := fun r hr k =>
    GlobalTheory.T.dominant_conjugate_unipotent_mem L σ n t r htD htS (hRP r hr).1 (hRP r hr).2.2 k
  obtain ⟨φ₀, hsph, h1, -⟩ := Final.SphericalExistsU L ϖ σ q n (n / 2) hU (by omega) (by omega) (fun i => (α i : ℂ)) hα
  have hIK := GlobalTheory.CompanionTheory.KUFactsU.iwU_le_KU σ n
  have hK : ∀ g, ∀ k ∈ KU σ n, φ₀ (g * k) = φ₀ g := fun g k hk => by
    simpa [chiDeltaU_one] using hsph 1 g k isBorelU_one hk
  have hφ₀ : φ₀ ∈ iwFix σ n q α :=
    ⟨fun b g hb => by simpa using hsph b g 1 hb (one_mem _), fun g i hi => hK g i (hIK hi)⟩
  haveI := finiteDimensional_iwFix hσ hσv q α
  exact abs_main (KU σ n) (IwU σ n) hIK hKI t R h1R hRI hRt hR (iwFix σ n q α)
    (fun φ hφ => ⟨fun b g hb => by
        show aOp R t φ (b * g) = _ * aOp R t φ g
        simp only [aOp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_assoc b, mul_assoc b, hφ.1 b _ hb], aOp_rightInv _ t R hRI hR φ hφ.2⟩)
    (fun φ hφ h0 => aOp_inj q hq _ hα hσ hσv t htD htS R h1R hRI φ hφ.1 hφ.2 h0)
    φ₀ hφ₀ hK h1 (fun j => SatU ϖ q (dosetInd ℂ (KU σ n) (t ^ j)) (fun i => (α i : ℂ)))
    (fun j => by
      have e := Final.SatakeInert L ϖ σ q n (n / 2) hU (by omega) (by omega) _ hα
        (dosetInd ℂ (KU σ n) (t ^ j)) (Final.DosetIndMem _ (KU σ n) ℂ _) φ₀ hsph
      have := congrFun e 1
      simpa [h1] using this) j₀
end GlobalTheory.CompanionTheory.SatPow
