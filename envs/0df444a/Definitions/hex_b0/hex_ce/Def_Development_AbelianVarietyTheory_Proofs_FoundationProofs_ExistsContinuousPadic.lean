-- Prove2me | Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:17:31.833043+00:00
-- url     : https://prove2.me/theorems/b0ce323e-acc3-566d-8ced-1525a863c06c
-- title:
--   Exists Continuous Padic
-- statement:
--   Definitions and structural lemmas for Exists Continuous Padic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
namespace GlobalTheory.LocalData
section Padic
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (l : ℕ) [hl : Fact l.Prime]
omit [IsUltrametricDist K] in
theorem not_dvd_den {q : ℚ} (hq : ‖(q : ℚ_[l])‖ ≤ 1) : ¬ l ∣ q.den := by
  intro hd
  have h1 : ‖((q.den : ℤ) : ℚ_[l])‖ < 1 := Padic.norm_intCast_lt_one_iff.2 (by exact_mod_cast hd)
  have h2 : (q.num : ℚ_[l]) = q * ((q.den : ℤ) : ℚ_[l]) := by
    have : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) this
  have h3 : ‖(q.num : ℚ_[l])‖ < 1 := by
    rw [h2, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hq (norm_nonneg _) h1
  have h4 : l ∣ q.num.natAbs := Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h3)
  exact hl.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced h4 hd)
def IsPrincipalPart (x : ℚ_[l]) (a : ℚ) : Prop :=
  (∃ n : ℕ, a.den = l ^ n) ∧ ‖x - (a : ℚ_[l])‖ ≤ 1
theorem exists_isPrincipalPart (x : ℚ_[l]) : ∃ a, IsPrincipalPart l x a := by
  have hp : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (‖x‖ + 1)⁻¹ by positivity) hp
  have hx : ‖x * (l : ℚ_[l]) ^ n‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖x‖ * ‖(l : ℚ_[l])‖ ^ n ≤ (‖x‖ + 1) * (‖x‖ + 1)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (by positivity)
  let z : ℤ_[l] := ⟨_, hx⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n z)
  refine ⟨(z.appr n : ℚ) / (l : ℚ) ^ n, ?_, ?_⟩
  · have : ((z.appr n : ℚ) / (l : ℚ) ^ n).den ∣ l ^ n := by
      have h := Rat.den_dvd (z.appr n : ℤ) ((l : ℤ) ^ n)
      rw [Rat.divInt_eq_div] at h
      simp only [Int.cast_natCast, Int.cast_pow] at h
      rw [← Nat.cast_pow (α := ℤ)] at h
      exact Int.natCast_dvd_natCast.1 h
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl.out).1 this
    exact ⟨k, hk⟩
  · have h1 : (c : ℚ_[l]) * (l : ℚ_[l]) ^ n = x * (l : ℚ_[l]) ^ n - (z.appr n : ℚ_[l]) := by
      have := congrArg (fun t : ℤ_[l] => (t : ℚ_[l])) hc
      simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sub, PadicInt.coe_natCast] at this
      exact this
    have h2 : x - (((z.appr n : ℚ) / (l : ℚ) ^ n : ℚ) : ℚ_[l]) = c := by
      push_cast
      field_simp
      linear_combination -h1
    rw [h2]
    exact c.2
theorem den_dvd_pow_sub {a b : ℚ} (ha : ∃ n : ℕ, a.den = l ^ n) (hb : ∃ n : ℕ, b.den = l ^ n) :
    (∃ n : ℕ, (a + b).den = l ^ n) ∧ ∃ n : ℕ, (a - b).den = l ^ n := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  have h1 := Rat.add_den_dvd a b
  have h2 := Rat.sub_den_dvd a b
  rw [hm, hn, ← pow_add] at h1 h2
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl.out).1 h1
  obtain ⟨k', -, hk'⟩ := (Nat.dvd_prime_pow hl.out).1 h2
  exact ⟨⟨k, hk⟩, k', hk'⟩
theorem IsPrincipalPart.add {x y : ℚ_[l]} {a b : ℚ} (ha : IsPrincipalPart l x a)
    (hb : IsPrincipalPart l y b) : IsPrincipalPart l (x + y) (a + b) := by
  refine ⟨(den_dvd_pow_sub l ha.1 hb.1).1, ?_⟩
  have : x + y - ((a + b : ℚ) : ℚ_[l]) = (x - a) + (y - b) := by push_cast; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)
theorem IsPrincipalPart.exp_eq {x : ℚ_[l]} {a b : ℚ} (ha : IsPrincipalPart l x a)
    (hb : IsPrincipalPart l x b) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) := by
  obtain ⟨n, hn⟩ := (den_dvd_pow_sub l ha.1 hb.1).2
  have h1 : ‖((a - b : ℚ) : ℚ_[l])‖ ≤ 1 := by
    have : ((a - b : ℚ) : ℚ_[l]) = (x - b) + -(x - a) := by push_cast; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb.2 (by rw [norm_neg]; exact ha.2))
  have h2 := not_dvd_den l h1
  have h3 : (a - b).den = 1 := by
    rcases n with _ | n
    · simpa using hn
    · exact absurd (hn ▸ dvd_pow_self l n.succ_ne_zero) h2
  have h4 : a = b + ((a - b).num : ℚ) := by
    rw [Rat.coe_int_num_of_den_eq_one h3]; ring
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨(a - b).num, ?_⟩
  have h5 : (a : ℂ) = b + ((a - b).num : ℂ) := by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) h4
  rw [h5]
  ring
def padicChar : AddChar ℚ_[l] ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * ((exists_isPrincipalPart l x).choose : ℂ))
  map_zero_eq_one' := by
    have h0 : IsPrincipalPart l 0 0 := ⟨⟨0, by simp⟩, by simp⟩
    rw [(exists_isPrincipalPart l 0).choose_spec.exp_eq l h0]
    simp
  map_add_eq_mul' x y := by
    rw [(exists_isPrincipalPart l (x + y)).choose_spec.exp_eq l
      ((exists_isPrincipalPart l x).choose_spec.add l (exists_isPrincipalPart l y).choose_spec),
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
end Padic
section Completion
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
@[reducible] def complRel : ValuativeRel (p.adicCompletion F) :=
  ValuativeRel.ofValuation (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ)))
end Completion
end GlobalTheory.LocalData
end


