-- Prove2me | solution 1 for GlobalTheory.KerStd.CofactorConverse.subst_xOfZ_zXY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:12:50.551453+00:00
-- url     : https://prove2.me/submissions/ea3b3542-df09-4094-867e-4b848749b824

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_KerStd_CofactorConverse_hasSubst_rho
import Theorems.hex_9b.hex_04.Thm_GlobalTheory_KerStd_CofactorConverse_cc_xOfZ
import Theorems.hex_ad.hex_1a.Thm_GlobalTheory_KerStd_CofactorConverse_log_xOfZ
import Theorems.hex_7e.hex_39.Thm_GlobalTheory_KerStd_CofactorConverse_map_zXY
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_CoboundarySeries_subst_single_var
import Theorems.hex_6e.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_subst_single_var
import Theorems.hex_ab.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_subst_single_var
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_bb.hex_94.Thm_Formalism_L2_Th1_D_Pair_subst_single_var
import Theorems.hex_3d.hex_97.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_single_var
import Theorems.hex_92.hex_df.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual2
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_subst_comb
import Theorems.hex_87.hex_55.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_zXY_eq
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
open scoped BigOperators
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.CofactorConverse
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog mvExp_add)
open Formalism.L2.Th1.D
open Formalism.L2.Th1.D.Pair
open Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel (pXY zXY_eq dual2 subst_comb)
open MvPowerSeries
variable {K0 K : Type} [Field K0] [Field K] {ι : Type} {d N0 N1 : ℕ} [NeZero d]
namespace GlobalTheory.KerStd.CofactorConverse
theorem _root_.solution [Fintype ι] [DecidableEq ι] {l : ℕ} (hl : 2 ≤ l) (hd : Even d) (j : K0 →+* K)
    (σ : K0 →+* K0) {om oms : ι → K0} (hfix : ∀ r, σ^[d] (om r) = om r ∧ σ^[d] (oms r) = oms r)
    (hT : TrDual d σ om oms) (s : ZMod d) (a : Fin N0) (b : Fin N1) :
    subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms) (subst (rho (K := K) a b) (map j (zXY l σ om oms s))) =
      X (s, a, b) := by
  have hx : HasSubst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms) :=
    hasSubst_of_constantCoeff_zero (cc_xOfZ hl j σ om oms)
  have hρ := hasSubst_rho (K := K) (ι := ι) a b
  rw [subst_comp_subst_apply hρ hx]
  have hψ : (fun x => subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms) (rho (K := K) a b x)) =
      fun x : Bool × ι => xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms (x.1, x.2, a, b) :=
    funext fun x => subst_X hx _
  rw [hψ]
  have hs : HasSubst fun x : Bool × ι => xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms (x.1, x.2, a, b) :=
    hasSubst_of_constantCoeff_zero fun x => cc_xOfZ hl j σ om oms _
  rw [map_zXY, subst_comb hs]
  simp only [subst_single_var hs, log_xOfZ hl j σ om oms a b]
  unfold linP
  have e : (∑ x : Bool × ι, C (j (mXY σ om oms s x)) *
        ∑ s' : ZMod d, C (j (pXY σ om oms x s')) * (X (s', a, b) : MvPowerSeries (ZV d N0 N1) K)) =
      ∑ s' : ZMod d, C (j (∑ x : Bool × ι, mXY σ om oms s x * pXY σ om oms x s')) *
        (X (s', a, b) : MvPowerSeries (ZV d N0 N1) K) := by
    simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul, map_mul, mul_assoc]
  rw [e]
  simp only [dual2 hd σ hfix hT]
  rw [Finset.sum_eq_single s]
  · simp
  · intro y _ hy
    rw [if_neg (fun h => hy h.symm), map_zero, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ s) h
end GlobalTheory.KerStd.CofactorConverse
