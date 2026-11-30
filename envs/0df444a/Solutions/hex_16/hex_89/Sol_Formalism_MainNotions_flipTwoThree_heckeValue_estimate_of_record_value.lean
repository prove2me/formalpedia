-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.heckeValue_estimate_of_record_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:31:14.230848+00:00
-- url     : https://prove2.me/submissions/22a2580e-9ca0-4629-82e4-425f31cef491

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums
import Theorems.hex_69.hex_82.Thm_Formalism_MainNotions_flipTwoThree_b_prod_places
import Theorems.hex_56.hex_ed.Thm_Formalism_MainNotions_flipTwoThree_b_opSqPl_nonneg
import Theorems.hex_8f.hex_03.Thm_Formalism_MainNotions_flipTwoThree_b_opSqPl_comp
import Theorems.hex_f2.hex_48.Thm_Formalism_MainNotions_flipTwoThree_b_chain_le
import Theorems.hex_0f.hex_f9.Thm_Formalism_MainNotions_flipTwoThree_b_meanK
import Theorems.hex_54.hex_cc.Thm_Formalism_MainNotions_flipTwoThree_b_Prhs_le
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn Cd Cper Cth C2 CP : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), adm1 D Cn Cper x → adm2 D Cn Cth x →
    Conclusion2 D Cn Cd C2 x → ProjectionOperatorEstimate D Cn CP x → Conclusion4 D Cn Cd C x := by
  obtain ⟨C, hC⟩ := b_meanK Cn Cper Cth C2
  refine ⟨|C| + |CP| * (4 * Cn + 5), fun D x h1 h2 hZ1 hPP u b L b' Sc eta hn hw hs hB hcl X hX1 hX2 hX3 hK hP => ?_⟩
  obtain ⟨hL1, hCn, hb4, hbb, hN, hsm, hL, h8⟩ := b_nums hn
  set F : (D.what₂.LL →+* ℂ) → ℝ := fun s => Prhs D u CP L b' Sc eta + ∑ j ∈ Finset.range D.R.m, Z1rhs D u C2 L j s with hF
  have hpt : ∀ s : D.what₂.LL →+* ℂ, opSqPl D ((D.fm u).lat 0) (D.fm u).ptLat (InfinitePlace.mk s)
      (((D.fm u).PtL hP).comp (chainL D u hK D.R.m le_rfl)) ≤ Real.exp (F s) := by
    intro s
    refine le_trans (b_opSqPl_comp D _ _ _ ((D.fm u).lat_good D.R.m) _ _ _) ?_
    rw [hF, Real.exp_add]
    refine mul_le_mul (hPP u b L b' Sc eta hn hw hs hB hP s) ?_ (b_opSqPl_nonneg _ _ _ _ _) (Real.exp_pos _).le
    exact b_chain_le D u hK (InfinitePlace.mk s) (fun j => Z1rhs D u C2 L j s)
      (fun i hi => hZ1 u b L b' Sc eta hn hw hcl X hX1 hX2 hX3 i hi (hK i hi) s) D.R.m le_rfl
  refine le_trans (b_prod_places _ F (fun v => b_opSqPl_nonneg _ _ _ _ _) hpt) (Real.exp_le_exp.2 ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hc : (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (D.what₂.LL →+* ℂ) := Fintype.card_pos_iff.2 ⟨D.what₂.embLL⟩
    exact_mod_cast this.ne'
  have hmean : (∑ s, F s) / (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) = Prhs D u CP L b' Sc eta +
      ∑ j ∈ Finset.range D.R.m, (∑ s, Z1rhs D u C2 L j s) / (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) := by
    rw [hF, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_comm, add_div, Finset.sum_div, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
  rw [hmean]
  have hsum : ∑ j ∈ Finset.range D.R.m, (∑ s, Z1rhs D u C2 L j s) / (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) ≤
      ∑ j ∈ Finset.range D.R.m, ((∑ t ∈ tops D, (aT D u t * Real.log (aT D u t) - aT D u t - aT D u t * logOm D t)) +
        LOW D u j + C * D.R.f * D.R.N D.R.m * b' * L) :=
    Finset.sum_le_sum fun j hj => hC D x h1 h2 u b L b' Sc eta hn hw j (Finset.mem_range.1 hj)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum ⊢
  have hP' := b_Prhs_le CP hn
  have hY : 0 ≤ (D.R.f : ℝ) * D.R.m * D.R.N D.R.m * b' * L := by positivity
  have hCY : (D.R.m : ℝ) * (C * D.R.f * D.R.N D.R.m * b' * L) ≤ |C| * ((D.R.f : ℝ) * D.R.m * D.R.N D.R.m * b' * L) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hY
    calc _ = C * ((D.R.f : ℝ) * D.R.m * D.R.N D.R.m * b' * L) := by ring
      _ ≤ _ := this
  have e : (|C| + |CP| * (4 * Cn + 5)) * D.R.f * D.R.m * D.R.N D.R.m * b' * L =
      |C| * ((D.R.f : ℝ) * D.R.m * D.R.N D.R.m * b' * L) +
        |CP| * (4 * Cn + 5) * ((D.R.f : ℝ) * D.R.m * D.R.N D.R.m * b' * L) := by ring
  rw [e]
  linarith
end Formalism.MainNotions.flipTwoThree
