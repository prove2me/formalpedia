-- Prove2me | solution 1 for GlobalTheory.RatEquiv.split_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:08:50.09021+00:00
-- url     : https://prove2.me/submissions/016e68d5-fc40-404a-ad6d-f0611acc795f

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_98.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalBasisFamily
import Theorems.hex_2c.hex_1b.Thm_GlobalTheory_RatEquiv_inert_int
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_NormSum_VacMove_exists_half_idem
import Theorems.hex_33.hex_1f.Thm_GlobalTheory_NormSum_VacMove_sgA_mem
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_NormSum_VacMove_sgA_sgA
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_NormSum_VacMove_zeroAt_mul
import Theorems.hex_a0.hex_24.Thm_GlobalTheory_OnCoord_embT_conj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RatEquiv
variable {D : D7}
namespace GlobalTheory.RatEquiv
theorem _root_.solution {y : D.host.E} (hy : y ≠ 0) (u : (AE D)ˣ) (hu : (u : AE D) = inc D (y / D.host.conj y)) :
    ∃ z x : (AE D)ˣ, SplitComp D u z ∧ x = z * sgU D x ∧ ∀ (n : ℕ) (χ : HeckeU D n),
      ((χ.f x : ℂˣ) : ℂ) ^ 2 * ∏ τ, embT D τ (y / D.host.conj y) ^ (χ.n τ) = 1 := by
  obtain ⟨ε, hε, h1, h2, h3⟩ := VacMove.exists_half_idem D
  have h1' : sgA D ε * sgA D ε = sgA D ε := by rw [← map_mul, h1]
  obtain ⟨e, he⟩ : ∃ e, e = ε + sgA D ε := ⟨_, rfl⟩
  rw [← he] at h3
  have hee : e * e = e := by rw [he]; linear_combination h1 + h1' + 2 * h2
  have hee' : (1 - e) * (1 - e) = 1 - e := by linear_combination hee
  have hse : sgA D e = e := by rw [he, map_add, VacMove.sgA_sgA, add_comm]
  have heO : e ∈ OhE D := he ▸ add_mem hε (VacMove.sgA_mem D hε)
  have hy' : D.host.conj y ≠ 0 := by simpa using hy
  set d := y / D.host.conj y with hdd
  have hd : d * D.host.conj d = 1 := by
    rw [hdd, map_div₀, VacMove.conj_conj]; field_simp
  have hd' : D.host.conj d * D.host.conj (D.host.conj d) = 1 := by rw [← map_mul, hd, map_one]
  have hdA : inc D d * inc D (D.host.conj d) = 1 := by rw [← map_mul, hd, map_one]
  have hyA : inc D y * inc D y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
  have hdy : inc D d * inc D (D.host.conj y) = inc D y := by rw [← map_mul, hdd, div_mul_cancel₀ _ hy']
  refine ⟨part hee hdA, part hee hyA, fun q hq => ⟨fun hi => ?_, fun hi => ?_⟩, ?_, fun n χ => ?_⟩
  · convert VacMove.zeroAt_mul D hq ((h3 q hq).1 hi) (inc D d - 1) using 1
    simp only [part]; ring
  · convert VacMove.zeroAt_mul D hq ((h3 q hq).2 hi) (1 - inc D d) using 1
    simp only [part, hu]; ring
  · ext
    change (1 - e) + e * inc D y = ((1 - e) + e * inc D d) * sgA D ((1 - e) + e * inc D y)
    rw [map_add, map_mul, map_sub, map_one, hse, PtsMem.sgA_inc]
    linear_combination (-(1 - inc D d - inc D (D.host.conj y) + inc D d * inc D (D.host.conj y))) * hee - e * hdy
  · have hk : χ.f (part hee' hdA) = 1 := by
      have hz : ∀ q : ℕ, q.Prime → ¬ InertQ D q → ZeroAt D q (1 - e) := fun q hq => (h3 q hq).2
      have h1e : 1 - e ∈ OhE D := sub_mem (one_mem _) heO
      refine χ.unr _ ⟨add_mem (sub_mem (one_mem _) h1e) (inert_int hd h1e hz),
        add_mem (sub_mem (one_mem _) h1e) (inert_int hd' h1e hz)⟩ fun q hq hi => ?_
      convert VacMove.zeroAt_mul D hq (hz q hq hi) (inc D d - 1) using 1
      simp only [part]; ring
    have hw : part hee' hyA = part hee' hdA * sgU D (part hee' hyA) := by
      ext
      change (1 - (1 - e)) + (1 - e) * inc D y =
        ((1 - (1 - e)) + (1 - e) * inc D d) * sgA D ((1 - (1 - e)) + (1 - e) * inc D y)
      simp only [map_add, map_mul, map_sub, map_one, hse, PtsMem.sgA_inc]
      linear_combination (-(1 - inc D d - inc D (D.host.conj y) + inc D d * inc D (D.host.conj y))) * hee' -
        (1 - e) * hdy
    have hw2 : χ.f (part hee' hyA) ^ 2 = 1 := by
      have a := χ.norm (part hee' hyA)
      have b := congrArg χ.f hw
      rw [map_mul, hk, one_mul] at b
      rw [map_mul, ← b] at a
      rw [pow_two, a]
    have hxw : Units.map (inc D).toMonoidHom (Units.mk0 y hy) = part hee hyA * part hee' hyA := by
      ext
      change inc D y = ((1 - e) + e * inc D y) * ((1 - (1 - e)) + (1 - e) * inc D y)
      linear_combination (1 - inc D y) ^ 2 * hee
    have ha := congrArg (· ^ 2) (χ.aut (Units.mk0 y hy))
    simp only [hxw, map_mul, mul_pow, one_pow, Units.val_mul, Units.val_mk0] at ha
    rw [← Units.val_pow_eq_pow_val (χ.f (part hee' hyA)), hw2, Units.val_one, mul_one, ← Finset.prod_pow] at ha
    rw [← ha]
    congr 1
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    congr 1
    have h0 : embT D τ y ≠ 0 := by simpa using hy
    rw [hdd, map_div₀, GlobalTheory.OnCoord.embT_conj, div_pow, ← Complex.mul_conj', pow_two, mul_div_mul_left _ _ h0]
end GlobalTheory.RatEquiv
