-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.sec_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:14:31.187468+00:00
-- url     : https://prove2.me/submissions/52d2f233-57a0-4dc7-bd67-92f2808b410b

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_sob_memLp
import Theorems.hex_f8.hex_82.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_cls_eq_of_sob
import Theorems.hex_18.hex_81.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_cls_congr
import Theorems.hex_cb.hex_94.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_sob_trans
import Theorems.hex_31.hex_dc.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_rR_cls
import Theorems.hex_2c.hex_9e.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_comm_of
import Theorems.hex_33.hex_6e.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_rho_inv_rho
import Theorems.hex_eb.hex_eb.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_rho_rho_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution (E : KMod n) [CompleteSpace E.V] {Ω : Msob μ E.V →ₗ[ℂ] Msob μ E.V} {T : Lp E.V 2 μ →L[ℂ] Lp E.V 2 μ}
    (hC : ClsFacts) (hO : SobOps) (hL : LgFacts) (hU : Unimod) (hR : RCalc)
    (F : FCalc (Lp E.V 2 μ) (Msob μ E.V) Ω T) (hrep : ∀ x ∈ Msob μ E.V, ∃ f, Sob μ f ∧ cls μ f = x)
    (hΩ : ∀ (f : Mat n → E.V) (hf : cls μ f ∈ Msob μ E.V), Sob μ f → (Ω ⟨cls μ f, hf⟩ : Lp E.V 2 μ) = cls μ (Om f))
    (g : C₀(ℝ, ℂ)) {f f' : Mat n → E.V} (hf : Sob μ f) (hs : IsSec E f) (hf' : Sob μ f')
    (hcl : cls μ f' = F.Φ g (cls μ f)) : IsSec E f' := by
  intro y hy k
  let S : Lp E.V 2 μ →L[ℂ] Lp E.V 2 μ := ((E.ρ k).compLpL 2 μ).comp (rR μ E.V (kk k))
  have hS : ∀ f : Mat n → E.V, Sob μ f → S (cls μ f) = cls μ (fun y => E.ρ k (f (y * (kk k).val))) := by
    intro f hf
    show (E.ρ k).compLpL 2 μ (rR μ E.V (kk k) (cls μ f)) = _
    rw [rR_cls hC hO hL hU hR hf, (hC n μ E.V hU).2.2.2.2 _ _ (sob_memLp (sob_trans hO hL hU hR hf _))]
  have hsob : ∀ f : Mat n → E.V, Sob μ f → Sob μ (fun y => E.ρ k (f (y * (kk k).val))) := fun f hf =>
    ((hO n μ E.V hL hU hR f hf).2.2.2.2 (kk k) (E.ρ k)).1
  have hfix : S (cls μ f) = cls μ f := by
    refine (hS f hf).trans (cls_congr hC hU fun y hy => ?_)
    have : (kk k).val = k.1 := rfl
    rw [this, hs y hy k, rho_rho_inv]
  have hc := comm_of hC hO hL hU hR F hrep hΩ S (E.ρ k) (kk k) hS g
  have h2 : S (cls μ f') = cls μ f' := by
    rw [hcl]
    have := congrArg (fun L : Lp E.V 2 μ →L[ℂ] Lp E.V 2 μ => L (cls μ f)) hc
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this, hfix]
  have hu := cls_eq_of_sob hC hU (hsob f' hf') hf' ((hS f' hf').symm.trans h2) y hy
  have : (kk k).val = k.1 := rfl
  rw [this] at hu
  rw [← hu, rho_inv_rho]
end GlobalTheory.CompanionTheory.WaveFc.Asm
