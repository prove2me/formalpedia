-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.ramifiedLattice_of_chain_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:15.420583+00:00
-- url     : https://prove2.me/submissions/555e1fc5-653c-45cb-acc8-a1fcc591e151

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_8f.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_numbers_of_nums
import Theorems.hex_f0.hex_a9.Thm_Formalism_MainNotions_flipTwoThree_tops_card
import Theorems.hex_e9.hex_44.Thm_Formalism_MainNotions_flipTwoThree_col_setup
import Theorems.hex_d7.hex_98.Thm_Formalism_MainNotions_flipTwoThree_arith5
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_26.Thm_Formalism_HermitianLattices_TraceIntegrality_zeta_proposition_second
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), max Cn 1 ≤ x → SlopeLowerOpenPart D → Conclusion5 D Cn C x := by
  classical
  obtain ⟨C, hC⟩ := Formalism.HermitianLattices.TraceIntegrality.zeta_proposition_second (2 * max Cn 0 + 4) (by positivity)
  refine ⟨max C 0 * max Cn 1, fun D x hx hZ u b L b' Sc eta hN hW Y => ?_⟩
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  rw [max_eq_left hCn] at hC
  set K := max Cn 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hSc : 1 ≤ Sc := hN.2.2.2.2.2.2.1
  have hb0 : 0 < b := hN.1
  have hx2 : 2 ≤ x := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨κ, lam, hκ, hanti, hwt, hwtp, hp1, hlk, ht0, ht1, ht2, hn1, hn2, hn3⟩ :=
    col_setup D u Cn x b L b' Sc eta K hK1 (le_max_left _ _) hN hW
  have hNum := numbers_of_nums K hK1 hx hN
  rw [hκ] at hNum
  have hkR : (D.R.k : ℝ) = ((κ + 1 : ℕ) : ℝ) + 1 := by rw [hκ]; push_cast; ring
  have hf : (Fintype.card D.what₂.Tau : ℝ) = D.R.f := by rw [D.what₂.card_Tau]
  have hf0 : (0 : ℝ) < (Fintype.card D.what₂.Tau : ℝ) := by
    rw [D.what₂.card_Tau]; unfold Ranks.f Ranks.n; positivity
  have hlow := hZ u Y
  unfold SlopeLow at hlow
  set mu := ((D.fm u).lat 0).mu with hmu
  set lT := Real.log (Tu D u) with hlT
  have hZ4 : ∀ τ, colAbsP D u τ * Real.log D.R.k + (D.R.k : ℝ) ^ 2 * Real.log (firstColumnSpread D u τ + D.R.k) =
      MeanSquareWeightBound (lam τ) := fun τ => by
    unfold MeanSquareWeightBound
    have e : ((plus (lam τ) 0 : ℤ) : ℝ) + (((κ + 1 : ℕ) : ℝ) + 1) =
        ((plus (lam τ) 0 : ℤ) : ℝ) + ((κ + 1 : ℕ) : ℝ) + 1 := by ring
    rw [hwtp τ, hp1 τ, hkR, e]
  simp only [hZ4, hwt] at hlow
  set δ := mu + (∑ τ, (wt (lam τ) : ℝ) / D.R.k * lT) + ∑ τ, MeanSquareWeightBound (lam τ) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have key := hC D.what₂.Tau Unit (tops D) (κ + 1) D.R.m D.R.t (D.R.N D.R.m) lam (aT D u) (bT D u)
    (x * b) b' L D.host.v lT (Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) eta (K * Sc) mu (fun _ => mu)
    (fun τ => -MeanSquareWeightBound (lam τ) + δ / (Fintype.card D.what₂.Tau : ℝ))
    (fun τ => MeanSquareWeightBound (lam τ) - δ / (Fintype.card D.what₂.Tau : ℝ))
    (fun τ => MeanSquareWeightBound (lam τ) - δ / (Fintype.card D.what₂.Tau : ℝ))
    hNum hanti ht0 ht1 ht2 hn1 hn2 (by simp [Formalism.HermitianLattices.TraceIntegrality.mean])
    (fun _ => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hf0.ne', Finset.sum_neg_distrib, hδ, ← hkR]
      ring)
    (fun τ => by ring) (fun τ => le_rfl)
    (fun τ => by have : 0 ≤ δ / (Fintype.card D.what₂.Tau : ℝ) := by positivity
                 linarith)
  rw [← hkR, hf, tops_card] at key
  refine le_trans ?_ key
  have hlk0 : 0 ≤ Real.log (D.R.k : ℝ) := Real.log_natCast_nonneg _
  have hlT0 : 0 ≤ lT := Real.log_natCast_nonneg _
  obtain ⟨e1, e2, e3, e4⟩ := arith5 C K (D.host.TT.card : ℝ) (x * b) (Real.log D.R.k) D.R.f D.R.k b' Sc lT L hK1
    (by positivity) (by positivity) hlk0 (by positivity) (by positivity) (by linarith) (by linarith) hlT0 (by linarith)
  linarith
end Formalism.MainNotions.flipTwoThree
