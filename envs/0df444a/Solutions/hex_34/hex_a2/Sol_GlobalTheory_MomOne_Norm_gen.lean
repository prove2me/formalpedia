-- Prove2me | solution 1 for GlobalTheory.MomOne.Norm.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:41:01.359346+00:00
-- url     : https://prove2.me/submissions/dcfd7b79-9d3b-4cfc-86a2-0649de4d6a4a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_07.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedMultiplicativeChart
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_MomOne_Norm_at_pow
import Theorems.hex_88.hex_51.Thm_GlobalTheory_MomOne_Norm_rt_prim
import Theorems.hex_ac.hex_c5.Thm_GlobalTheory_MomOne_Norm_norm_qpow
import Theorems.hex_2e.hex_3f.Thm_GlobalTheory_MomOne_Norm_pow_le
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MomOne_Norm_norm_le
import Theorems.hex_97.hex_5c.Thm_GlobalTheory_MomOne_Norm_div_ok
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_83.Thm_GlobalTheory_MomOne_MulSeries_norm_zc
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_MomOne_MulSeries_zc_eq
import Theorems.hex_03.hex_ff.Thm_GlobalTheory_MomOne_OKArith_norm_zc
import Theorems.hex_7c.hex_c8.Thm_GlobalTheory_MomOne_OKArith_zc_eq
import Theorems.hex_6e.hex_05.Thm_GlobalTheory_MomOne_ShiftComp_norm_zc
import Theorems.hex_06.hex_b4.Thm_GlobalTheory_MomOne_okArith
import Theorems.hex_5a.hex_a7.Thm_GlobalTheory_T_cpSeriesMultiplicativeShift_comp_and_subst
import Theorems.hex_6e.hex_64.Thm_GlobalTheory_T_multiplicativeCoord_add_and_complexMul
import Theorems.hex_ea.hex_70.Thm_GlobalTheory_T_smallPoint_multiplicativeCoordinate_existsUnique
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Norm
variable {q : ℕ} [hq : Fact q.Prime]
variable {d : ℕ} (hd : d.Prime) (h16 : d % 16 = 7) (hs : Split d q)
include hd h16 hs
namespace GlobalTheory.MomOne.Norm
theorem _root_.solution (M : Mdl q) {ω : ℂ_[q]} (hL : IsOK d M.L) (h : M.MChart ω) (n : ℕ) :
    ∃ u b : ℤ, M.At ω (M.ι (rt q n)) (((u : ℂ) + (b : ℂ) * wK d) / (q : ℂ) ^ n) ∧
      ‖M.ι (conj ((u : ℂ) + (b : ℂ) * wK d))‖ ≤ (q : ℝ) ^ (-(n : ℤ)) ∧ (n ≠ 0 → ¬ (q : ℤ) ∣ b) := by
  obtain ⟨hex, -, huq, hlat, h10⟩ := GlobalTheory.T.smallPoint_multiplicativeCoordinate_existsUnique q M ω h
  obtain ⟨⟨-, -, hring⟩, hint, -, hid, -⟩ := okArith d q M.ι hd h16 hs
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.out.one_lt
  have hη : M.ι (rt q n) ^ (q ^ n) = 1 := by rw [← map_pow, (rt_prim n).pow_eq_one, map_one]
  have hlt : ‖M.ι (rt q n) - 1‖ < 1 :=
    ((GlobalTheory.T.cpSeriesMultiplicativeShift_comp_and_subst q).2 _ n 0 0 0 hη (by simp) ⟨0, fun m => by simp⟩).1
  obtain ⟨p, hp⟩ := hex _ hlt
  have kill : ∀ z, M.At ω 1 z ↔ InOK d z := fun z => by
    rw [hlat 1 0 z h10, zero_sub, neg_mem_iff, hL]
  have h1 := at_pow M h hp (q ^ n)
  rw [hη, kill] at h1
  obtain ⟨u, b, hub⟩ := h1
  have hpe : p = ((u : ℂ) + (b : ℂ) * wK d) / (q : ℂ) ^ n := by
    rw [← hub]; push_cast; field_simp
  have hc : ‖M.ι (conj ((u : ℂ) + (b : ℂ) * wK d))‖ ≤ (q : ℝ) ^ (-(n : ℤ)) := by
    obtain ⟨e, he, he1, he2⟩ := hid (n + 1) 1 (by simp)
    have hce := (hring e e he he).2.2.2
    obtain ⟨⟨a, ha⟩, -⟩ := hint _ hce
    have h2 := (GlobalTheory.T.multiplicativeCoord_add_and_complexMul q M ω h).2 (conj e) a n 0 _ p
      (fun l hl => (hL _).2 (hring _ _ hce ((hL _).1 hl)).2.1) ha
      (by
        rw [Nat.cast_zero, sub_zero, ← OKArith.norm_zc, ← OKArith.zc_eq, ← ha]
        exact he2.trans (pow_le _ _ (by omega))) hη hp
    rw [pow_zero, kill] at h2
    have h3 := norm_le hd h16 hs M.ι (hring _ _ h2 h2).2.2.2
    have hne : ‖M.ι e‖ = 1 := by
      rw [Nat.cast_one, one_mul] at he1
      have : ‖M.ι e - 1‖ < ‖(1 : ℂ_[q])‖ := by
        rw [norm_one]
        exact he1.trans_lt (zpow_lt_one_of_neg₀ hq1 (by omega))
      have h5 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne
      rw [sub_add_cancel, max_eq_right this.le, norm_one] at h5
      exact h5
    have e1 : e * conj ((u : ℂ) + (b : ℂ) * wK d) = (q : ℂ) ^ n * conj (conj e * p) := by
      rw [← hub]; simp only [map_mul, Complex.conj_conj, map_natCast]; push_cast; ring
    have e2 := congrArg (fun z => ‖M.ι z‖) e1
    simp only [map_mul M.ι, norm_mul, hne, one_mul, map_pow M.ι, map_natCast, norm_qpow] at e2
    rw [e2]
    exact mul_le_of_le_one_right (by positivity) h3
  refine ⟨u, b, hpe ▸ hp, hc, fun hn hb => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h4 := div_ok hd h16 hs M.ι 1 u b (by simpa using hb) (hc.trans (pow_le _ _ (by omega)))
  have e3 : ((u : ℂ) + (b : ℂ) * wK d) / (q : ℂ) ^ 1 = ((q ^ m : ℕ) : ℂ) * p := by
    rw [hpe, Nat.succ_eq_add_one]; push_cast; field_simp; ring
  rw [e3, ← kill] at h4
  have h5 := huq _ _ _ (at_pow M h hp (q ^ m)) h4
  rw [← map_pow, ← map_one M.ι] at h5
  have h6 := (rt_prim (q := q) (m + 1)).dvd_of_pow_eq_one _ (M.ι.injective h5)
  have := (Nat.pow_dvd_pow_iff_le_right hq.out.one_lt).1 h6
  omega
end GlobalTheory.MomOne.Norm
