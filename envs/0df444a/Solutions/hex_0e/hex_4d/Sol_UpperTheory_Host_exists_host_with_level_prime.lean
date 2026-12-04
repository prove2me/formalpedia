-- Prove2me | solution 1 for UpperTheory.Host.exists_host_with_level_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:40:06.617484+00:00
-- url     : https://prove2.me/submissions/2b48dc2b-df9d-4d27-9e13-19fe66893ed4

import Mathlib
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicArithmetic_ShortNorms_typePrimesN
import Definitions.hex_00.hex_15.Def_Development_AutomorphicArithmetic_ShortNorms_levelPrimeN
import Definitions.hex_93.hex_02.Def_Development_AutomorphicArithmetic_ShortNorms_MulLogLeRpowEventually
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBoundStatement
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Theorems.hex_2e.hex_64.Thm_UpperTheory_Host_cyclic_two_power_frame_facts
import Theorems.hex_7f.hex_07.Thm_UpperTheory_Host_exists_host_with_primes_cyclic_two_power
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_EX_HostVal_one_le
import Theorems.hex_ac.hex_8c.Thm_GlobalTheory_EX_pairWin_self
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_72.hex_aa.Thm_GlobalTheory_Mem_An_normOne_iff_host
import Theorems.hex_51.hex_d4.Thm_GlobalTheory_Mem_An_normOne_modEq_one_and_of_dvd
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_03.hex_4f.Thm_GlobalTheory_T_normPrimesImagQuad_short_interval_lower_bound
import Theorems.hex_3b.hex_29.Thm_QH_pairEx
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
import Theorems.hex_44.hex_d5.Thm_UpperTheory_T3_levelPrimeN
import Theorems.hex_3d.hex_57.Thm_UpperTheory_T3_qdBig
import Theorems.hex_2d.hex_29.Thm_UpperTheory_T3_typePrimesN
import Theorems.hex_5a.hex_fe.Thm_UpperTheory_Top_PairGood_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_72.hex_4d.Thm_UpperTheory_Top_pairHyp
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
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits GlobalTheory.EX NumberField
namespace UpperTheory.Host
theorem _root_.solution (eps c : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hc : 1 / 2 ≤ c) :
    ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks), s.eps = eps → x0 ≤ s.x → RankVal s R → 2 ≤ R.e →
      R.toFrame = Formalism.HC.cyclicFrame R.e →
      ∃ (H : Host R) (T : ℕ) (π : 𝓞 H.E), T.Prime ∧ T ∈ H.levelPrimes ∧ (T ≠ H.pde ∧ T ≠ H.pde') ∧ (π : H.E) ∈ H.K ∧
        (π : H.E) * H.conj (π : H.E) = (T : H.E) ∧
        (π - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)} ∧
        (∀ i, H.g i % (H.QS * H.q * H.d) = 1) ∧ Disjoint (Formalism.CyclotomicNorms.BB R.r (H.g 0)) (Formalism.CyclotomicNorms.BB R.r (H.g 1)) ∧
        H.TT = Finset.univ ∧ H.T2 = {0} ∧ H.ccK = ⊤ ∧ H.Lw = Lwv s ∧ H.splitBound = ⌊s.x ^ (eps / 5)⌋₊ ∧
        H.QS = 2 ^ (R.e + 2) ∧ UpperTheory.Top.WinPair eps s.x H.q H.d ∧
        Real.log ((H.QS : ℝ) * H.q * H.d) ≤ 3 * s.x ^ (eps / 5) * Real.log s.x ^ 2 ∧
        (∀ i, ((R.k : ℝ) * s.b) ^ 8 ≤ (H.g i : ℝ) ∧ (H.g i : ℝ) ≤ 2 * ((R.k : ℝ) * s.b) ^ 8 ∧ (H.g i : ℝ) ≤ s.b ^ 9) ∧
        s.b ^ (c * (R.m : ℝ)) ≤ (T : ℝ) ∧ (T : ℝ) ≤ s.b ^ (2 * c * (R.m : ℝ)) := by
  have hS : UpperTheory.T3.ShortNorm := GlobalTheory.T.normPrimesImagQuad_short_interval_lower_bound
  obtain ⟨x1, hb⟩ := rank_basic_bounds eps h0 h1
  obtain ⟨x2, hP⟩ := QH.pairEx 1 one_pos eps 1 h0 h1 le_rfl
  obtain ⟨x3, hQ⟩ := UpperTheory.T3.qdBig eps 1 h0 h1
  obtain ⟨x4, hG⟩ := UpperTheory.T3.typePrimesN hS eps h0
  obtain ⟨x5, hT⟩ := UpperTheory.T3.levelPrimeN hS eps h0 h1 c 9 (by linarith) (by norm_num)
  obtain ⟨x6, hl⟩ := Filter.eventually_atTop.1 (((isLittleO_log_rpow_atTop h0).bound (c := 1 / 41) (by norm_num)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 4))
  refine ⟨max (max x1 x2) (max (max x3 x4) (max x5 (max x6 8))), fun s R hs hx hR he hφ => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, hx5, hx6, hx8⟩ := hx
  subst hs
  obtain ⟨bf, -, br, kr, -, -, scaledRowVectorOperator, -, -, -, -, -, -, -, -, ml, -⟩ := hb s R rfl hx1 hR
  obtain ⟨l1, l4⟩ := hl s.x hx6
  have hx0 : 0 < s.x := by linarith
  have mono : ∀ {a b : ℝ}, a ≤ b → s.x ^ a ≤ s.x ^ b := fun h => Real.rpow_le_rpow_of_exponent_le (by linarith) h
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at l1
  obtain ⟨q, d, hqd, -⟩ := hP s.x hx2
  obtain ⟨hyp, hsp, -⟩ := UpperTheory.Top.pairHyp _ _ _ _ hqd
  obtain ⟨hbig, d100⟩ := hQ { s with J := 1, one_le_J := le_rfl } R s.x q d rfl hx3 hR le_rfl (pairWin_self _) hqd
  obtain ⟨-, -, hn⟩ := cyclic_two_power_frame_facts hφ
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hyp.1.pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hyp.2.1.pos
  have hz : 1 ≤ s.x ^ (s.eps / 5) := Real.one_le_rpow (by linarith) (by linarith)
  have hlog : Real.log (((2 ^ (R.e + 2) : ℕ) : ℝ) * q * d) ≤ 3 * s.x ^ (s.eps / 5) * Real.log s.x ^ 2 := by
    have a1 : ((2 ^ (R.e + 2) : ℕ) : ℝ) ≤ s.x ^ (4 : ℝ) := by
      have b1 : ((2 ^ (R.e + 2) : ℕ) : ℝ) = 2 * R.f := by
        rw [show R.f = 2 * R.n from rfl, hn]; push_cast; ring
      rw [b1, show (4 : ℝ) = 1 + 3 by norm_num, Real.rpow_add hx0, Real.rpow_one]
      gcongr; linarith
    have a2 := Real.log_le_log (by positivity) a1
    rw [Real.log_rpow hx0] at a2
    rw [Real.log_mul (by positivity) hd0.ne', Real.log_mul (by positivity) hq0.ne']
    have a3 : 4 * Real.log s.x ≤ Real.log s.x ^ 2 := by nlinarith
    have a4 : Real.log s.x ^ 2 ≤ s.x ^ (s.eps / 5) * Real.log s.x ^ 2 := le_mul_of_one_le_left (by positivity) hz
    have a5 : s.x ^ (s.eps / 5) ≤ s.x ^ (s.eps / 5) * Real.log s.x ^ 2 := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith [hqd.q_up, hqd.d_up]
  have hd16 := hqd.d_mod
  have hN0 : 0 < 2 ^ (R.e + 2) * q * d := by have := hyp.1.pos; positivity
  have hM : UpperTheory.T3.ModAt s.x s.eps (2 ^ (R.e + 2) * q * d) d :=
    ⟨hyp.2.1, by omega, d100, hN0, Dvd.intro_left _ rfl, by simpa using hlog⟩
  obtain ⟨g, hg, hne, hdis⟩ := hG s.x hx4 _ d R.k R.r hM (by omega) (by omega) br
  have hbb : Real.exp (s.x ^ s.eps) = s.b := rfl
  rw [hbb] at hg
  have hb2 : 2 ≤ s.b := by have := Real.add_one_le_exp s.L; unfold Scale.b; linarith
  have hb0 : 0 < s.b := by linarith
  have bk : (R.k : ℝ) ≤ s.x ^ (5 : ℝ) := le_trans (by exact_mod_cast kr) br
  have k1 : (1 : ℝ) ≤ R.k := by exact_mod_cast (by omega : 1 ≤ R.k)
  have g9 : ∀ i, (g i : ℝ) ≤ s.b ^ 9 := fun i => by
    have a1 : (R.k : ℝ) ^ 8 ≤ s.x ^ ((5 : ℝ) * (8 : ℕ)) := by rw [Real.rpow_mul_natCast hx0.le]; gcongr
    have a2 : 2 * s.x ^ ((5 : ℝ) * (8 : ℕ)) ≤ s.x ^ (41 : ℝ) := by
      rw [show (41 : ℝ) = 1 + 5 * (8 : ℕ) by norm_num, Real.rpow_add hx0, Real.rpow_one]
      gcongr; linarith
    have a3 : s.x ^ (41 : ℝ) ≤ s.b := by
      rw [Real.rpow_def_of_pos hx0, ← hbb]; exact Real.exp_le_exp.2 (by linarith)
    have a5 : 2 * (R.k : ℝ) ^ 8 ≤ s.b := by linarith
    calc (g i : ℝ) ≤ 2 * ((R.k : ℝ) * s.b) ^ 8 := (hg i).2.2.1
      _ = 2 * (R.k : ℝ) ^ 8 * s.b ^ 8 := by ring
      _ ≤ s.b * s.b ^ 8 := by gcongr
      _ = s.b ^ 9 := by ring
  have h61 : ∀ i, 61 < g i := fun i => by
    have a1 : (1 * 2 : ℝ) ^ 8 ≤ ((R.k : ℝ) * s.b) ^ 8 := by gcongr
    have a2 : (61 : ℝ) < g i := by linarith [(hg i).2.1]
    exact_mod_cast a2
  have lg : ∀ i, Real.log (g i) ≤ 9 * s.x ^ s.eps := fun i => by
    refine (Real.log_le_log (by exact_mod_cast (hg i).1.pos) (g9 i)).trans (le_of_eq ?_)
    rw [Real.log_pow, ← hbb, Real.log_exp]; norm_num
  have f1 : (1 : ℝ) ≤ R.f := by
    have : 1 ≤ R.f := by rw [show R.f = 2 * R.n from rfl, hn]; have := Nat.two_pow_pos R.e; omega
    exact_mod_cast this
  have hV : (1 : ℝ) ≤ (R.f : ℝ) * R.k := one_le_mul_of_one_le_of_one_le f1 k1
  obtain ⟨T, Tp, T1, T2, Tn⟩ := hT s.x hx5 _ d (g 0) (g 1) R.m hM (hg 0).1.one_le (hg 1).1.one_le (lg 0) (lg 1)
    ((mono (by linarith)).trans ml) 1 (s.b ^ (c * (R.m : ℝ))) le_rfl (Real.one_le_rpow (by linarith) (by norm_num))
    (by positivity) (by rw [Real.log_rpow hb0, ← hbb, Real.log_exp])
  have m2 : (2 : ℝ) ≤ R.m := by exact_mod_cast hm
  have hbT : s.b ≤ s.b ^ (c * (R.m : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one s.b]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have T61 : 61 < T := by
    have a1 := Real.add_one_le_exp (s.x ^ s.eps)
    have a2 : (61 : ℝ) < T := by linarith
    exact_mod_cast a2
  have h3 : q ≠ 3 := by
    have h2 := R.rank_add_five_le
    have : 1 * 1 ≤ R.t * R.r := Nat.mul_le_mul (by omega) (by omega)
    have := hbig.1
    rw [mul_assoc] at this
    omega
  obtain ⟨H, rfl, rfl, e3, e4, rfl, e6, e7, e8, e9, e10, e11, e12⟩ := exists_host_with_primes_cyclic_two_power R hφ he hyp hbig h3
    ⌊s.x ^ (s.eps / 5)⌋₊ (fun p hp h2 hle => hsp p hp h2 ((Nat.le_floor_iff (by positivity)).1 hle)) g (fun i => (hg i).1)
    hne h61 T (Lwv s) (by unfold Lwv; omega) (Tp.odd_of_ne_two (by omega))
  rw [← e3] at hlog hg Tn hN0
  obtain ⟨π, pK, pn, pc⟩ := (GlobalTheory.Mem.An.normOne_iff_host R H _ T).1 Tn
  refine ⟨H, T, π, Tp, by rw [e8]; simp, ⟨by omega, by omega⟩, pK, pn, pc, fun i => ?_, hdis, e10, e11, e9, e12, e4, e3, hqd,
    hlog, fun i => ⟨(hg i).2.1, (hg i).2.2.1, g9 i⟩, T1.le, ?_⟩
  · have a := (GlobalTheory.Mem.An.normOne_modEq_one_and_of_dvd H.d _ _ (by omega) (hg i).2.2.2).1
    exact (show _ % _ = 1 % _ from a).trans (Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : 1 < H.d) (Nat.le_of_dvd hN0 (Dvd.intro_left _ rfl))))
  · rw [show 2 * c * (R.m : ℝ) = c * R.m + c * R.m by ring, Real.rpow_add hb0]
    refine T2.trans ?_
    gcongr
    linarith
end UpperTheory.Host
