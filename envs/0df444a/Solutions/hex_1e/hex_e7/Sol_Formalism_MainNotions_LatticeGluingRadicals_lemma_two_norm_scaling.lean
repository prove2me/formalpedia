-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_two_norm_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:12.367656+00:00
-- url     : https://prove2.me/submissions/1f2832a2-6d6a-47af-8e54-6c5f191745a6

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_b0.hex_0a.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_X_le_orth
import Theorems.hex_aa.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_difference
import Theorems.hex_ea.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_Gval
import Theorems.hex_53.hex_33.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_tauG
import Theorems.hex_e5.hex_1f.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_G_pos
import Theorems.hex_19.hex_ef.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_cramer
import Theorems.hex_42.hex_16.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_nrm_X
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hc : StarConj E) {T T' : ℕ} (hT : 0 < T) (hT' : 0 < T') (F : LFlag S r (T : E))
    (F' : LFlag S r (T' : E)) (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hG : Gval F F' ≠ 0)
    (hP : PosX F) (τ : E →+* ℂ) {y y' : S.V} (hy : y ∈ orth S (Xplus F)) (hy' : y' ∈ Xsp F')
    {al al' : E} (h : SgRel F F' y y' al al') :
    (T : ℝ) * ‖τ al‖ ^ 2 = chSh T T' F F' τ ^ 2 * nrm S τ y ∧
      (T' : ℝ) * ‖τ al'‖ ^ 2 = invSh T T' F F' τ ^ 2 * nrm S τ y := by
  have hn := lemma_two_norm_difference hc F F' hz hz' τ hy (b_X_le_orth F' hy') h
  rw [b_nrm_X F' τ hy', sub_zero] at hn
  have hcr := b_cramer F F' hz hz' hy hy' h
  have hTr : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hTr' : (0 : ℝ) < T' := Nat.cast_pos.2 hT'
  by_cases hD : Dr F F' = 0
  · have hD1 : Dr1 F F' ≠ 0 := by
      intro h1
      apply hG
      rw [b_Gval, h1, hD]
      simp
    have hal : al' = 0 := by
      rw [hD, zero_mul] at hcr
      exact (mul_eq_zero.1 hcr).resolve_left hD1
    simp only [chSh, invSh, if_pos hD]
    rw [hn, hal]
    simp
  · have hd : 0 < ‖τ (Dr F F')‖ := norm_pos_iff.2 ((map_ne_zero τ).2 hD)
    have hcr' : ‖τ (Dr1 F F')‖ * ‖τ al'‖ = ‖τ (Dr F F')‖ * ((T : ℝ) * ‖τ al‖) := by
      have := congrArg (fun v => ‖τ v‖) hcr
      simpa [map_mul, norm_mul] using this
    have hGp := (b_G_pos hc hT F F' hz hz' hG hP τ).1
    rw [b_tauG hc, Complex.ofReal_re] at hGp
    have hch : ch T T' F F' τ ^ 2 =
        ‖τ (Dr1 F F')‖ ^ 2 / (‖τ (Dr F F')‖ ^ 2 * ((T : ℝ) * T')) := by
      unfold ch
      rw [map_div₀, norm_div, div_pow, div_pow, Real.sq_sqrt (by positivity), div_div]
    have h1 : 1 < ch T T' F F' τ ^ 2 := by
      rw [hch, lt_div_iff₀ (by positivity)]
      linarith
    have hsh : sh T T' F F' τ ^ 2 = ch T T' F F' τ ^ 2 - 1 := by
      unfold sh
      exact Real.sq_sqrt (by linarith)
    have key : (T : ℝ) * ‖τ al‖ ^ 2 = ch T T' F F' τ ^ 2 * ((T' : ℝ) * ‖τ al'‖ ^ 2) := by
      have ha : ‖τ al‖ = ‖τ (Dr1 F F')‖ * ‖τ al'‖ / (‖τ (Dr F F')‖ * T) := by
        rw [eq_div_iff (by positivity)]
        linarith
      rw [hch, ha]
      field_simp
    have hne : ch T T' F F' τ ^ 2 - 1 ≠ 0 := by linarith
    simp only [chSh, invSh, if_neg hD]
    rw [div_pow, div_pow, one_pow, hsh, hn, key]
    constructor
    · field_simp
    · field_simp
end Formalism.MainNotions.LatticeGluingRadicals
