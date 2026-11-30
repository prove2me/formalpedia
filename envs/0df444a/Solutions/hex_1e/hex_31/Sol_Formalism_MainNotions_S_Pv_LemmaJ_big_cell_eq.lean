-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.LemmaJ.big_cell_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:09.249627+00:00
-- url     : https://prove2.me/submissions/d2a3e5e5-2d83-4af5-8fec-2b4b126413f5

import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_27.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SLemOm
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Theorems.hex_46.hex_5f.Thm_P2M_Formalism_MainNotions_S_Pv_LemmaJ_hsNormSq_nonneg__a3354090715e
import Theorems.hex_59.hex_c7.Thm_Formalism_MainNotions_S_Pv_LemmaJ_psi_one
import Theorems.hex_dc.hex_37.Thm_Formalism_MainNotions_S_Pv_LemmaJ_Gf_big
import Theorems.hex_0f.hex_79.Thm_Formalism_MainNotions_S_Pv_LemmaJ_bcWeight_ne
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_8f.hex_a2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_herm
import Theorems.hex_d9.hex_46.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_one
import Theorems.hex_97.hex_5f.Thm_Formalism_MainNotions_InterlacingSignCuts_bigCell_D
import Theorems.hex_bb.hex_d0.Thm_Formalism_MainNotions_S_Lem_orbRStabBig
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_a2.hex_cd.Thm_Formalism_QuantumDeterminants_BesselUnipotentEquiv_psi_one
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_b3.hex_27.Thm_Formalism_QuantumDeterminants_bigCellMem
import Theorems.hex_f9.hex_f4.Thm_Formalism_QuantumDeterminants_bigCellMinors
import Theorems.hex_e8.hex_ea.Thm_Formalism_QuantumDeterminants_bigCellZhat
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
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Pv.LemmaJ
theorem _root_.solution : BigCellEq := by
  intro D τ w w' θ W hW lam' A hA hT hT' f hfEq μsec hsec
  have hW' := hW
  obtain ⟨-, -, hz, hz', hTz, hTz', hG, -, -, -, -, -, -, -⟩ := hW'
  have hk2 : 2 ≤ D.R.k := by have := Formalism.MainNotions.BridgeLemma.five_le_k D; omega
  unfold jNorm2 MMv jNormSq
  rw [show (toBessel D τ w w' θ W lam' A hW hA hT hT').z = W.z from rfl,
    show (toBessel D τ w w' θ W lam' A hW hA hT hT').z' = W.z' from rfl, hTz, hTz']
  refine lintegral_congr fun q => ?_
  by_cases hw0 : bcWeight D.R.k D.R.rS (Tr D w) (Tr D w') q = 0
  · rw [hw0, zero_mul, zero_mul]
  obtain ⟨hc, hζ⟩ := bcWeight_ne hk2 hw0
  congr 2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hsNormSq_nonneg' _)]
  congr 1

  set g := bigCell D.R.k D.R.rS q.1 (μsec q.2) with hgdef
  have hζ' : Tz D.R.k D.R.rS W.z * Tz D.R.k D.R.rS W.z' < Complex.normSq q.2 := by rw [hTz, hTz']; exact hζ
  have hμ := (hsec.2 q.2 hζ').1
  have hgU : g ∈ UH (Hpk D.R.k D.R.rS) := Formalism.QuantumDeterminants.bigCellMem _ _ _ _ hc hμ
  have hGp := Gf_big hz hz' hsec q.1 hc q.2 hζ'
  have hRS := Formalism.MainNotions.S.Lem.orbRStabBig _ _ _ _ hc hμ
  have hgi : g⁻¹ * g = 1 := by
    have hu := WeylGroupFacts.isUnit_of_uh hgU
    exact Matrix.nonsing_inv_mul _ hu
  set one : Mt D.R.k D.R.rS := fun i j => (1 : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ) i j
    with hone
  have hof : (Matrix.of one : Matrix _ _ ℂ) = 1 := rfl
  have hRel : IsRelStab (toBessel D τ w w' θ W lam' A hW hA hT hT') g := by
    intro a ha
    rw [hRS] at ha
    rw [Set.mem_singleton_iff.1 ha, Matrix.mul_one, hgi]
    show psi _ _ W.z _ 1 = psi _ _ W.z' _ 1
    rw [psi_one hz, psi_one hz']
  have hHaar : IsHaarOn (RStab D.R.k D.R.rS g) (Measure.dirac one) := by
    refine ⟨inferInstance, Measure.dirac_ne_zero, ?_, ?_⟩
    · have hset : {x : Mt D.R.k D.R.rS | Matrix.of x ∉ ({1} : Set (Matrix _ _ ℂ))} = {one}ᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_compl_iff]
        refine not_congr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
        funext i j
        exact congrFun (congrFun h i) j
      rw [hRS, hset, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    · intro s hs
      rw [hRS] at hs
      rw [Set.mem_singleton_iff.1 hs]
      have hl1 : lmulM (k := D.R.k) (r := D.R.rS) (1 : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ) = id := by
        funext x i j
        simp [lmulM]
      rw [hl1, Measure.map_id]
  have hOQ : IsOrbQuot (toBessel D τ w w' θ W lam' A hW hA hT hT') g (Measure.dirac one)
      (pairMeas (toBessel D τ w w' θ W lam' A hW hA hT hT')) := by
    intro F hF
    refine lintegral_congr fun x => ?_
    rw [lintegral_dirac]
    congr 1
    unfold stabAct
    rw [hof, Matrix.one_mul, Matrix.mul_one, hgi, Matrix.one_mul]
    rfl
  have hpt : (fun i j => (g⁻¹ * Matrix.of one * g) i j : Mt D.R.k D.R.rS) = one := by
    funext i j; rw [hof, Matrix.mul_one, hgi]
  have hmc : Measurable (fun x : Mt D.R.k D.R.rS => fun i j => (g⁻¹ * Matrix.of x * g) i j) := by
    apply Continuous.measurable
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j
  have hQM : IsQuotMeas W.μG ((Measure.dirac one).map (fun x => fun i j => (g⁻¹ * Matrix.of x * g) i j)) W.μG := by
    have hmapd : (Measure.dirac one).map (fun x => fun i j => (g⁻¹ * Matrix.of x * g) i j) = Measure.dirac one := by
      ext s hs
      rw [Measure.map_apply hmc hs, Measure.dirac_apply' _ (hmc hs), Measure.dirac_apply' _ hs]
      have hiff : one ∈ (fun x : Mt D.R.k D.R.rS => fun i j => (g⁻¹ * Matrix.of x * g) i j) ⁻¹' s ↔ one ∈ s := by
        rw [Set.mem_preimage]
        exact iff_of_eq (congrArg (· ∈ s) hpt)
      simp only [Set.indicator]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.1 h1) h2
      · exact absurd (hiff.2 h2) h1
      · rfl
    rw [hmapd]
    intro F hF
    refine lintegral_congr fun x => ?_
    rw [lintegral_dirac]
    congr 1
    funext i j
    rw [hof, Matrix.one_mul]
    rfl
  have hMo : Formalism.FourierDecayAlt.C2.IsMonomial (Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS W.z W.z' g) := by
    rw [hgdef, Formalism.QuantumDeterminants.bigCellZhat _ _ _ _ _ _ hz hz']
    refine ⟨Equiv.refl _, fun a => if h : a.val < D.R.rS then q.1 ⟨a.val, h⟩ else
      herm (Hpk D.R.k D.R.rS) (Matrix.mulVec (bigCell D.R.k D.R.rS q.1 (μsec q.2)) W.z') W.z, fun a => ?_, ?_⟩
    · by_cases h : a.val < D.R.rS
      · simp only [dif_pos h]; exact hc _
      · simp only [dif_neg h]
        have hz0 := (Formalism.QuantumDeterminants.bigCellMinors _ _ _ _ q.1 (μsec q.2) hz hz').2.2 hc
        have hζ0 : q.2 ≠ 0 := by
          intro e; rw [e, Complex.normSq_zero] at hζ'
          have : 0 ≤ Tz D.R.k D.R.rS W.z * Tz D.R.k D.R.rS W.z' := by rw [hTz, hTz']; positivity
          linarith
        have h1 := Formalism.MainNotions.InterlacingSignCuts.bigCell_D D.R.k D.R.rS W.z W.z' hz hz' q.1 hc (μsec q.2)
        rw [(hsec.2 q.2 hζ').2] at h1
        rw [← hz0]
        unfold zeta
        rw [h1.2, mul_div_cancel_left₀ _ h1.1]
        exact hζ0
    · ext i j
      simp only [Formalism.FourierDecayAlt.C2.monoP, Matrix.diagonal_apply, Matrix.of_apply, Equiv.refl_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  have e1 := hfEq g hgU hGp hMo hRel (Measure.dirac one) W.μG (pairMeas (toBessel D τ w w' θ W lam' A hW hA hT hT'))
    hHaar hOQ hQM
  rw [e1]
  rfl
end Formalism.MainNotions.S.Pv.LemmaJ
