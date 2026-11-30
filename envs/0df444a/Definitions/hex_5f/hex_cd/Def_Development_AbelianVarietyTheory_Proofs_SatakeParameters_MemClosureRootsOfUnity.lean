-- Prove2me | Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureRootsOfUnity
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureRootsOfUnity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:32:38.71148+00:00
-- url     : https://prove2.me/theorems/5fcd2e9a-b67b-5c2f-94cd-ed01d10ecc0a
-- title:
--   Mem Closure Roots Of Unity
-- statement:
--   Definitions and structural lemmas for Mem Closure Roots Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureRootsOfUnity.lean

import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open Filter Topology
namespace GlobalTheory.WittRootsOfUnity
theorem add_pow_of_cast_eq_zero {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) (h0 : (p : A) = 0)
    (a b : A) (m : ℕ) : (a + b) ^ p ^ m = a ^ p ^ m + b ^ p ^ m := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  ·
    have : Fact p.Prime := ⟨hp⟩
    have : CharP A p := (CharP.charP_iff_prime_eq_zero hp).2 h0
    exact add_pow_char_pow ..
theorem neg_pow_of_cast_eq_zero {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) (h0 : (p : A) = 0)
    (a : A) (m : ℕ) : (-a) ^ p ^ m = -a ^ p ^ m := by

  have h := add_pow_of_cast_eq_zero hp h0 a (-a) m
  rw [add_neg_cancel, zero_pow (pow_ne_zero _ hp.ne_zero)] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
def mu (K : Type*) [Field K] (p : ℕ) : Set K := {ζ | ∃ n, 0 < n ∧ n.Coprime p ∧ ζ ^ n = 1}
theorem pow_pow_eq_self_of_pow_eq_self {A : Type*} [Monoid A] {q : ℕ} {a : A} (h : a ^ q = a) (k : ℕ) :
    a ^ q ^ k = a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]
theorem frobenius_periodic_add_and_mul {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) (h0 : (p : A) = 0)
    {a b : A} (ha : ∃ f, 0 < f ∧ a ^ p ^ f = a) (hb : ∃ f, 0 < f ∧ b ^ p ^ f = b) :
    (∃ f, 0 < f ∧ (a + b) ^ p ^ f = a + b) ∧ (∃ f, 0 < f ∧ (a * b) ^ p ^ f = a * b) := by
  obtain ⟨f, hf, ha⟩ := ha
  obtain ⟨g, hg, hb⟩ := hb

  have ha' : a ^ p ^ (f * g) = a := by rw [pow_mul]; exact pow_pow_eq_self_of_pow_eq_self ha g
  have hb' : b ^ p ^ (f * g) = b := by rw [mul_comm, pow_mul]; exact pow_pow_eq_self_of_pow_eq_self hb f
  exact ⟨⟨f * g, Nat.mul_pos hf hg, by rw [add_pow_of_cast_eq_zero hp h0, ha', hb']⟩,
    ⟨f * g, Nat.mul_pos hf hg, by rw [mul_pow, ha', hb']⟩⟩
theorem exists_frobenius_periodic_of_mem_mu {K : Type*} [Field K] {p : ℕ} {ζ : K} (hζ : ζ ∈ mu K p) :
    ∃ f, 0 < f ∧ ζ ^ p ^ f = ζ := by
  obtain ⟨n, hn, hcop, h1⟩ := hζ

  refine ⟨n.totient, Nat.totient_pos.2 hn, ?_⟩
  have hmod : p ^ n.totient % n = 1 % n := Nat.ModEq.pow_totient hcop.symm
  rw [pow_eq_pow_mod _ h1, hmod, ← pow_eq_pow_mod _ h1, pow_one]
theorem frob_periodic {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) {x : K}
    (hx : x ∈ Subring.closure (mu K p)) :
    ∃ f, 0 < f ∧ ∃ s ∈ Subring.closure (mu K p), x ^ p ^ f - x = p * s := by

  let I : Ideal (Subring.closure (mu K p)) := Ideal.span {((p : ℕ) : Subring.closure (mu K p))}
  have h0 : ((p : ℕ) : Subring.closure (mu K p) ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have key : ∀ (y : K) (hy : y ∈ Subring.closure (mu K p)),
      ∃ f, 0 < f ∧ (Ideal.Quotient.mk I ⟨y, hy⟩) ^ p ^ f = Ideal.Quotient.mk I ⟨y, hy⟩ := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem z hz =>
      obtain ⟨f, hf, hz'⟩ := exists_frobenius_periodic_of_mem_mu hz
      refine ⟨f, hf, ?_⟩
      rw [← map_pow]
      congr 1
      exact Subtype.ext (by simpa using hz')
    | zero =>
      refine ⟨1, one_pos, ?_⟩
      show (Ideal.Quotient.mk I 0) ^ p ^ 1 = Ideal.Quotient.mk I 0
      rw [map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]
    | one =>
      refine ⟨1, one_pos, ?_⟩
      show (Ideal.Quotient.mk I 1) ^ p ^ 1 = Ideal.Quotient.mk I 1
      rw [map_one, one_pow]
    | add z w hz hw ihz ihw =>
      obtain ⟨f, hf, h⟩ := (frobenius_periodic_add_and_mul hp h0 ihz ihw).1
      refine ⟨f, hf, ?_⟩
      show (Ideal.Quotient.mk I (⟨z, hz⟩ + ⟨w, hw⟩)) ^ p ^ f = Ideal.Quotient.mk I (⟨z, hz⟩ + ⟨w, hw⟩)
      rw [map_add]
      exact h
    | neg z hz ih =>
      obtain ⟨f, hf, h⟩ := ih
      refine ⟨f, hf, ?_⟩
      show (Ideal.Quotient.mk I (-⟨z, hz⟩)) ^ p ^ f = Ideal.Quotient.mk I (-⟨z, hz⟩)
      rw [map_neg, neg_pow_of_cast_eq_zero hp h0, h]
    | mul z w hz hw ihz ihw =>
      obtain ⟨f, hf, h⟩ := (frobenius_periodic_add_and_mul hp h0 ihz ihw).2
      refine ⟨f, hf, ?_⟩
      show (Ideal.Quotient.mk I (⟨z, hz⟩ * ⟨w, hw⟩)) ^ p ^ f = Ideal.Quotient.mk I (⟨z, hz⟩ * ⟨w, hw⟩)
      rw [map_mul]
      exact h
  obtain ⟨f, hf, h⟩ := key x hx
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨f, hf, c, c.2, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this
section Normed
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {p : ℕ}
def W (K : Type*) [NormedField K] (p : ℕ) : Subring K :=
  (Subring.closure (mu K p)).topologicalClosure
omit [IsUltrametricDist K] in
theorem isClosed_divisorComponent : IsClosed (W K p : Set K) :=
  Subring.isClosed_topologicalClosure _
omit [IsUltrametricDist K] in
theorem mem_W_of_mem {x : K} (hx : x ∈ Subring.closure (mu K p)) : x ∈ W K p :=
  Subring.le_topologicalClosure _ hx
omit [IsUltrametricDist K] in
theorem mem_closure_roots_of_unity {x : K} (hx : x ∈ W K p) :
    x ∈ closure (Subring.closure (mu K p) : Set K) :=
  hx
theorem norm_le_one_of_mem {x : K} (hx : x ∈ Subring.closure (mu K p)) : ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem z hz =>

    obtain ⟨n, hn, -, h1⟩ := hz
    have : ‖z‖ ^ n = 1 := by rw [← norm_pow, h1, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').1 this).le
  | zero => simp
  | one => simp
  | add z w _ _ hz hw => exact (IsUltrametricDist.norm_add_le_max z w).trans (max_le hz hw)
  | neg z _ hz => rwa [norm_neg]
  | mul z w _ _ hz hw => rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg w) hw
theorem norm_le_one_of_mem_W {x : K} (hx : x ∈ W K p) : ‖x‖ ≤ 1 :=
  closure_minimal (fun y hy => norm_le_one_of_mem hy) (isClosed_le continuous_norm continuous_const)
    (mem_closure_roots_of_unity hx)
omit [IsUltrametricDist K] in
theorem inv_one_sub_mem {u : K} (hu : u ∈ W K p) (h1 : ‖u‖ < 1) : (1 - u)⁻¹ ∈ W K p := by
  have hu1 : (1 - u) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h, norm_one] at h1
    exact lt_irrefl _ h1

  have hsum : ∀ N, ∑ i ∈ Finset.range N, u ^ i = (1 - u)⁻¹ * (1 - u ^ N) := fun N =>
    (eq_inv_mul_iff_mul_eq₀ hu1).2 (mul_neg_geom_sum u N)
  have ht : Tendsto (fun N => ∑ i ∈ Finset.range N, u ^ i) atTop (𝓝 (1 - u)⁻¹) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).const_sub 1).const_mul (1 - u)⁻¹
    simp only [sub_zero, mul_one] at this
    simpa only [hsum] using this
  exact (isClosed_divisorComponent (K := K) (p := p)).mem_of_tendsto ht
    (Eventually.of_forall fun N => sum_mem fun i _ => pow_mem hu i)
omit [IsUltrametricDist K] in
theorem div_mem_of_mem (hp : p.Prime) {r : K} (hr : r ∈ Subring.closure (mu K p)) (h1 : ‖r‖ < 1) :
    r / p ∈ W K p := by
  by_cases hp0 : (p : K) = 0
  · rw [hp0, div_zero]; exact zero_mem _
  obtain ⟨f, hf, s, hs, hfs⟩ := frob_periodic hp hr
  obtain ⟨t, ht⟩ : ∃ t, p ^ f = t + 2 := ⟨p ^ f - 2, by have := Nat.one_lt_pow hf.ne' hp.one_lt; omega⟩

  have hu1 : ‖r ^ (t + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (Nat.succ_ne_zero t)
  have h1u : (1 - r ^ (t + 1)) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h, norm_one] at hu1
    exact lt_irrefl _ hu1
  have e1 : r * (1 - r ^ (t + 1)) = -(p * s) := by
    rw [ht] at hfs
    linear_combination (-1 : K) * hfs
  have key : r / p = -s * (1 - r ^ (t + 1))⁻¹ := by
    refine div_eq_of_eq_mul hp0 ?_
    calc r = r * (1 - r ^ (t + 1)) * (1 - r ^ (t + 1))⁻¹ := (mul_inv_cancel_right₀ h1u r).symm
      _ = -(p * s) * (1 - r ^ (t + 1))⁻¹ := by rw [e1]
      _ = -s * (1 - r ^ (t + 1))⁻¹ * p := by ring
  rw [key]
  exact mul_mem (neg_mem (mem_W_of_mem hs)) (inv_one_sub_mem (mem_W_of_mem (pow_mem hr _)) hu1)
omit [IsUltrametricDist K] in

theorem div_mem (hp : p.Prime) {w : K} (hw : w ∈ W K p) (h1 : ‖w‖ < 1) : w / p ∈ W K p := by

  have hw' : w ∈ closure ({y : K | ‖y‖ < 1} ∩ (Subring.closure (mu K p) : Set K)) :=
    (isOpen_lt continuous_norm continuous_const).inter_closure ⟨h1, mem_closure_roots_of_unity hw⟩
  have := map_mem_closure (t := (W K p : Set K)) (continuous_id.div_const (p : K)) hw'
    fun y hy => div_mem_of_mem hp hy.2 hy.1
  rw [isClosed_divisorComponent.closure_eq] at this
  exact this
theorem inv_mem_of_mem (hp : p.Prime) (hpn : ‖(p : K)‖ < 1) {r : K}
    (hr : r ∈ Subring.closure (mu K p)) (h1 : ‖r‖ = 1) : r⁻¹ ∈ W K p := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at h1
  obtain ⟨f, hf, s, hs, hfs⟩ := frob_periodic hp hr
  obtain ⟨t, ht⟩ : ∃ t, p ^ f = t + 2 := ⟨p ^ f - 2, by have := Nat.one_lt_pow hf.ne' hp.one_lt; omega⟩
  have e1 : r * (r ^ (t + 1) - 1) = p * s := by
    rw [ht] at hfs
    linear_combination hfs

  have hn : ‖1 - r ^ (t + 1)‖ < 1 := by
    have h2 : ‖r‖ * ‖r ^ (t + 1) - 1‖ = ‖(p : K)‖ * ‖s‖ := by rw [← norm_mul, ← norm_mul, e1]
    rw [h1, one_mul] at h2
    rw [norm_sub_rev, h2]
    calc ‖(p : K)‖ * ‖s‖ ≤ ‖(p : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_le_one_of_mem hs) (norm_nonneg _)
      _ < 1 := by rwa [mul_one]
  have hinv : (r ^ (t + 1))⁻¹ ∈ W K p := by
    have := inv_one_sub_mem (sub_mem (one_mem _) (mem_W_of_mem (pow_mem hr (t + 1)))) hn
    rwa [sub_sub_cancel] at this
  have e2 : r⁻¹ = r ^ t * (r ^ (t + 1))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hr0), pow_succ', inv_mul_cancel_left₀ hr0]
  rw [e2]
  exact mul_mem (mem_W_of_mem (pow_mem hr t)) hinv
theorem inv_mem (hp : p.Prime) (hpn : ‖(p : K)‖ < 1) {w : K} (hw : w ∈ W K p) (h1 : ‖w‖ = 1) :
    w⁻¹ ∈ W K p := by

  obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 (mem_closure_roots_of_unity hw) 1 one_pos
  have hd' : ‖r - w‖ < 1 := by rwa [dist_eq_norm, norm_sub_rev] at hd
  have hr1 : ‖r‖ = 1 := by
    apply le_antisymm
    · calc ‖r‖ = ‖w + (r - w)‖ := by rw [add_sub_cancel]
        _ ≤ max ‖w‖ ‖r - w‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le h1.le hd'.le
    · by_contra hlt
      push_neg at hlt
      have : ‖w‖ < 1 :=
        calc ‖w‖ = ‖r + (w - r)‖ := by rw [add_sub_cancel]
          _ ≤ max ‖r‖ ‖w - r‖ := IsUltrametricDist.norm_add_le_max _ _
          _ < 1 := max_lt hlt (by rwa [norm_sub_rev])
      linarith
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr1
  have hri : r⁻¹ ∈ W K p := inv_mem_of_mem hp hpn hr hr1
  have ht : (r - w) * r⁻¹ ∈ W K p := mul_mem (sub_mem (mem_W_of_mem hr) hw) hri
  have htn : ‖(r - w) * r⁻¹‖ < 1 := by rw [norm_mul, norm_inv, hr1, inv_one, mul_one]; exact hd'
  have hweq : (1 - (r - w) * r⁻¹) * r = w := by
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hr0, mul_one, sub_sub_cancel]
  rw [← hweq, mul_inv]
  exact mul_mem (inv_one_sub_mem ht htn) hri
theorem exists_unit (hp : p.Prime) (hp0 : (p : K) ≠ 0) (hpn : ‖(p : K)‖ < 1) {w : K}
    (hw : w ∈ W K p) (hw0 : w ≠ 0) : ∃ k : ℕ, w / p ^ k ∈ W K p ∧ ‖w / p ^ k‖ = 1 := by
  by_contra hcon
  push_neg at hcon

  have hall : ∀ k : ℕ, w / (p : K) ^ k ∈ W K p := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      have hlt : ‖w / (p : K) ^ k‖ < 1 := lt_of_le_of_ne (norm_le_one_of_mem_W ih) (hcon k ih)
      have := div_mem hp ih hlt
      rwa [div_div, ← pow_succ] at this
  have hle : ∀ k : ℕ, ‖w‖ ≤ ‖(p : K)‖ ^ k := by
    intro k
    have h := norm_le_one_of_mem_W (hall k)
    have hpos : 0 < ‖(p : K)‖ ^ k := pow_pos (norm_pos_iff.2 hp0) k
    rwa [norm_div, norm_pow, div_le_one hpos] at h
  have : ‖w‖ ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hpn) hle
  exact hw0 (norm_le_zero_iff.1 this)
def F (hp : p.Prime) (hp0 : (p : K) ≠ 0) (hpn : ‖(p : K)‖ < 1) : Subfield K where
  carrier := {x | ∃ k : ℕ, (p : K) ^ k * x ∈ W K p}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have e : (p : K) ^ (k + l) * (a + b) = p ^ l * (p ^ k * a) + p ^ k * (p ^ l * b) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem (natCast_mem _ _) _) hk) (mul_mem (pow_mem (natCast_mem _ _) _) hl)
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have e : (p : K) ^ (k + l) * (a * b) = (p ^ k * a) * (p ^ l * b) := by ring
    rw [e]
    exact mul_mem hk hl
  neg_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [mul_neg]; exact neg_mem hk⟩
  inv_mem' := by
    rintro a ⟨k, hk⟩
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    obtain ⟨l, hl, hl1⟩ := exists_unit hp hp0 hpn hk (mul_ne_zero (pow_ne_zero _ hp0) ha)
    refine ⟨l, ?_⟩
    have e : (p : K) ^ l * a⁻¹ = p ^ k * (p ^ k * a / p ^ l)⁻¹ := by field_simp
    rw [e]
    exact mul_mem (pow_mem (natCast_mem _ _) _) (inv_mem hp hpn hl hl1)
end Normed
end GlobalTheory.WittRootsOfUnity


