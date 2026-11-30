-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.key_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:44.547333+00:00
-- url     : https://prove2.me/submissions/7678d4fc-d869-4ccb-8ecc-0c7939e7133b

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
import Theorems.hex_6b.hex_76.Thm_GlobalTheory_CompanionTheory_KeyAsm_lowAlg_model
import Theorems.hex_6d.hex_90.Thm_GlobalTheory_CompanionTheory_KeyAsm_exists_section
import Theorems.hex_eb.hex_f0.Thm_GlobalTheory_CompanionTheory_KeyAsm_toL2_zero_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_66.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_congr_of_forall_inUJ_eq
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
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KeyAsm
theorem _root_.solution : LowAlg → HolFacts → EquivSection → RhoRep → ActEquiv → RhoTorus → TorW → Transfer →
    Exhaust → BetaWeight → PositivityTheory.RgDs.Key := by
  intro hLow hHol hSec hRho hAct _ _ hTr hEx hBeta n ε lam T μ hHC hMu hP S hfd hle hK
  haveI := hfd
  haveI : CompleteSpace S := FiniteDimensional.complete ℂ S
  obtain ⟨m, s, hs1, hs2⟩ := exists_section hSec hRho hAct hEx hP S hle hK
  have hwt : ∀ (η : Fin n → ℝ) (x : S),
      Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) η (x : L2 ε) →
      betaF T μ (s x) ∈ Submodule.span ℂ (Set.range fun w : List (Fin n × Fin n) => lw w (PhiO μ)) ∧
      ∀ c, lop (Matrix.single c c 1) (betaF T μ (s x)) =
        ((((μ c : ℤ) : ℝ) + η c - lowK ε lam c : ℝ) : ℂ) • betaF T μ (s x) := by
    intro η x hx
    refine hBeta n ε (lowK ε lam) T μ m η (s x) fun θ k hk => ?_
    have hσ : sigS S hK k x = Complex.exp (((∑ c, η c * θ c : ℝ) : ℂ) * Complex.I) • x := by
      refine Subtype.ext ?_
      show rreg ε (toMK k) x = _
      have hm : toMK k ∈ Formalism.REAL.Kset ε := k.2
      rw [hk] at hm ⊢
      exact hx θ hm
    rw [← hs2, hσ, map_smul]
  refine ⟨Matrix (Fin n) (Fin n) ℂ → ℂ, inferInstance, inferInstance, betaLin T μ m ∘ₗ s, PhiO μ, ?_, ?_, ?_⟩
  · intro S' hS' hK' hne
    by_contra hcon
    push_neg at hcon
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    apply hv0
    let x : S := ⟨v, hS' hv⟩
    have hz : ∀ k, betaF T μ (rhoA T m k (s x)) = 0 := fun k => by
      rw [← hs2 k x]
      exact hcon (sigS S hK k x) (hK' _ k.2 v hv)
    have hF : ∀ g, inUJ ε g → actF T (PsiM T μ) (s x) g = (0 : Matrix (Fin n) (Fin n) ℂ → ℂ) g := by
      intro g₀ hg₀
      obtain ⟨W, hW, k₀, h⟩ := hTr n ε lam T μ m hHC hMu (s x) g₀ hg₀
      rw [h g₀ (mem_of_mem_nhds hW) hg₀]
      simp [hz]
    have hL : actL T (PsiM T μ) (s x) = 0 := (toL2_congr_of_forall_inUJ_eq hF).trans (toL2_zero_eq_zero ε)
    have h := hs1 x
    rw [hL, map_zero] at h
    exact congrArg Subtype.val h.symm
  · intro η x hx hne
    obtain ⟨hb, hl⟩ := hwt η x hx
    obtain ⟨c, hc1, hc2⟩ := (lowAlg_model hLow hHol μ (fun c => ((μ c : ℤ) : ℝ) + η c - lowK ε lam c)
      hb hl hne).1
    refine ⟨c, hc1, ?_⟩
    funext a
    have h := congrFun hc2 a
    simp only [Pi.add_apply] at h ⊢
    linarith
  · intro x hx
    by_cases h0 : betaF T μ (s x) = 0
    · exact ⟨0, by rw [zero_smul]; exact h0⟩
    · obtain ⟨hb, hl⟩ := hwt _ x hx
      exact (lowAlg_model hLow hHol μ (fun c => ((μ c : ℤ) : ℝ) + lowK ε lam c - lowK ε lam c)
        hb hl h0).2 (by funext a; simp)
end GlobalTheory.CompanionTheory.KeyAsm
