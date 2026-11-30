-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerFc.rowLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:29.791482+00:00
-- url     : https://prove2.me/submissions/1257fcb4-94bf-44d7-a6ea-593754a184c9

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_cc.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowLeftInvariant
import Theorems.hex_f4.hex_e7.Thm_GlobalTheory_CompanionTheory_KerFc_unitaryUnit_inv_val
import Theorems.hex_bd.hex_49.Thm_GlobalTheory_CompanionTheory_KerFc_inner_cls_lTr
import Theorems.hex_83.hex_a3.Thm_GlobalTheory_CompanionTheory_KerFc_isSec_lTr
import Theorems.hex_ec.hex_56.Thm_GlobalTheory_CompanionTheory_KerFc_inner_rho
import Theorems.hex_16.hex_a7.Thm_GlobalTheory_CompanionTheory_KerFc_one_mem_GLs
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.KerFc
theorem _root_.solution (hLS : LtSob) (hLC : LtComm) : RowLeft := by
  intro n _ _ μ _ E _ Ω T F c hStd h A hR hRow k y hy v
  have hStd' := hStd
  obtain ⟨hLg, hUn, hRC, hSG, hAE, hWS, hWC, hCS, hSO, hPW, hS1, hS2, hS3, hS4, hOm, hc⟩ := hStd'
  have hCF := hCS.2.2.2.2.1 n μ E.V hUn
  have hSB := hCS.2.2.2.2.2.1 n μ E.V hLg hUn hRC
  obtain ⟨C, hC⟩ := hSO n μ E Ω T F hLg hUn hRC hSG hAE hCS hOm h hR
  have hLt := hLS n μ E.V hLg hUn hRC
  have hL2 : ∀ {f : Mat n → E.V}, Sob μ f → MemLp (fun y : G n => f y.val) 2 μ := fun hf => hf.2 []
  set x : G n := unitaryUnit k with hx
  set r : Mat n → E.V := fun y => A y v with hr
  set b : Mat n → E.V := fun y => A y (E.ρ k⁻¹ v) with hb
  set a : Mat n → E.V := lTr x r with ha
  have hrow := hRow v
  have hrowb := hRow (E.ρ k⁻¹ v)
  have hrS : Sob μ r := hrow.1
  have hbS : Sob μ b := hrowb.1
  have haS : Sob μ a := (hLt x r hrS).1
  have haSec : IsSec E a := isSec_lTr x hrow.2.1
  have hkey : ∀ ψ : Mat n → E.V, Sob μ ψ → IsSec E ψ → ⟪cls μ a, cls μ ψ⟫_ℂ = ⟪cls μ b, cls μ ψ⟫_ℂ := by
    intro ψ hψ hψs
    obtain ⟨ψ', hψ'S, hψ's, hψ'c, -⟩ := hC (cls μ ψ) (subset_closure ⟨ψ, hψ, hψs, rfl⟩)
    have hlψ := (hLt x⁻¹ ψ hψ).1
    have hlψ' := (hLt x⁻¹ ψ' hψ'S).1
    have hcomm := hLC n μ E Ω T F c hStd h x⁻¹ ψ ψ' hψ hψ'S hψ'c
    have e1 : ⟪cls μ a, cls μ ψ⟫_ℂ = ⟪cls μ r, cls μ (lTr x⁻¹ ψ)⟫_ℂ :=
      inner_cls_lTr μ x r ψ (hL2 hrS) (hL2 haS) (hL2 hψ) (hL2 hlψ)
    have e2 := hrow.2.2 (lTr x⁻¹ ψ) (lTr x⁻¹ ψ') hlψ (isSec_lTr _ hψs) hlψ' (isSec_lTr _ hψ's) hcomm
    have e3 : lTr x⁻¹ ψ' 1 = E.ρ k (ψ' 1) := by
      have h1 := hψ's 1 (one_mem_GLs n) k⁻¹
      rw [inv_inv, one_mul] at h1
      simpa only [lTr, mul_one, hx, unitaryUnit_inv_val] using h1
    have e4 := hrowb.2.2 ψ ψ' hψ hψs hψ'S hψ's hψ'c
    rw [e1, e2, e3, inner_rho, ← e4]
  set ψ : Mat n → E.V := (-1 : ℂ) • b + a with hψd
  have hψS : Sob μ ψ := ((hSB b hbS).2.2.2.1 (-1) a haS).1
  have hbSec : IsSec E b := hrowb.2.1
  have hψs : IsSec E ψ := by
    intro g hg k'
    simp only [hψd, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rw [hbSec g hg k', haSec g hg k']
  have hcψ : cls μ ψ = cls μ a - cls μ b := by
    rw [hψd, hCF.2.1 (-1) b a (hL2 hbS) (hL2 haS)]
    simp [sub_eq_add_neg, add_comm]
  have hz := hkey ψ hψS hψs
  have hzero : cls μ a - cls μ b = 0 := by
    rw [hcψ] at hz
    have : ⟪cls μ a - cls μ b, cls μ a - cls μ b⟫_ℂ = 0 := by
      rw [inner_sub_left, hz, sub_self]
    exact inner_self_eq_zero.mp this
  have hfin := hCF.1 a b haS.1.continuousOn hbS.1.continuousOn (hL2 haS) (hL2 hbS) (sub_eq_zero.mp hzero) y hy
  exact hfin
end GlobalTheory.CompanionTheory.KerFc
