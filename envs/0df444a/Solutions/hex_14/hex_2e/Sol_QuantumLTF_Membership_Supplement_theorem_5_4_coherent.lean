-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.theorem_5_4_coherent
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-28T06:31:28.237837+00:00
-- url     : https://prove2.me/submissions/83ae11a2-3966-4ad3-b595-6c6941511b66

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Theorems.hex_d1.hex_f9.Thm_QuantumLTF_Membership_Supplement_band_channel_algebra_54
import Theorems.hex_ee.hex_55.Thm_QuantumLTF_Membership_Supplement_occupation_to_nsil_54
import Theorems.hex_97.hex_ff.Thm_QuantumLTF_Membership_Supplement_nsil_symmetrize_54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Theorems.hex_95.hex_9a.Thm_QuantumLTF_Membership_Supplement_bitonic_routing_54

set_option autoImplicit false

namespace Aux_Thm54

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement
open Thm49Primitives

lemma real_log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

lemma clog2_add_one_bound {X : ℕ} (hX : 3 ≤ X) :
    ((Nat.clog 2 (X + 2) + 1 : ℕ) : ℝ) ≤ (4 / Real.log 2) * Real.log X := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := Nat.clog 2 (X + 2)
  have hc1 : 1 ≤ c := by
    dsimp [c]
    by_contra hc0
    have hcz : c = 0 := by omega
    have hle := Nat.le_pow_clog (b := 2) (by norm_num) (X + 2)
    change X + 2 ≤ 2 ^ c at hle
    rw [hcz, pow_zero] at hle
    omega
  have hpred_lt : c - 1 < c := by omega
  have hpow_lt : 2 ^ (c - 1) < X + 2 := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hpred_lt
  have hpow_le : (2 : ℝ) ^ (c - 1) ≤ 2 * (X : ℝ) := by
    norm_cast
    omega
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (c - 1) := by positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog_pow : ((c - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log X := by
    have h1 := Real.log_le_log hpow_pos hpow_le
    have h2 : Real.log ((2 : ℝ) ^ (c - 1)) = ((c - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have h3 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log X :=
      Real.log_mul (by norm_num) hXpos.ne'
    linarith
  have hc_le : ((c - 1 : ℕ) : ℝ) ≤ 1 + Real.log X / Real.log 2 := by
    have hdiv := (le_div_iff₀ hlog2_pos).mpr hlog_pow
    calc ((c - 1 : ℕ) : ℝ) ≤ (Real.log 2 + Real.log X) / Real.log 2 := hdiv
      _ = 1 + Real.log X / Real.log 2 := by field_simp
  have hlogX_ge : Real.log 2 ≤ Real.log X := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (by omega : 2 ≤ X)
  have h1_le : (1 : ℝ) ≤ Real.log X / Real.log 2 := (one_le_div hlog2_pos).mpr hlogX_ge
  have heq : ((Nat.clog 2 (X + 2) + 1 : ℕ) : ℝ) = ((c - 1 : ℕ) : ℝ) + 2 := by
    have hnat : Nat.clog 2 (X + 2) + 1 = (c - 1) + 2 := by dsimp [c]; omega
    rw [hnat]
    push_cast
    rfl
  rw [heq]
  calc ((c - 1 : ℕ) : ℝ) + 2 ≤ 3 + Real.log X / Real.log 2 := by linarith
    _ ≤ 3 * (Real.log X / Real.log 2) + Real.log X / Real.log 2 := by linarith
    _ = (4 / Real.log 2) * Real.log X := by ring

lemma s_bound_n_pos {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ (3 / Real.log 2) * Real.log (n + 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn1_ge : Real.log 2 ≤ Real.log (n + 1) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (by omega : 2 ≤ n + 1)
  have h1_le : (1 : ℝ) ≤ Real.log (n + 1) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn1_ge
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.clog_one_right, zero_add, Nat.cast_one]
    have h2 : ((1 : ℝ) + 1) = 2 := by norm_num
    rw [h2]
    field_simp
    norm_num
  · have hn2 : 2 ≤ n := by omega
    let c := Nat.clog 2 n
    have hc1 : 1 ≤ c := by
      dsimp [c]
      by_contra hc0
      have hcz : c = 0 := by omega
      have hle := Nat.le_pow_clog (b := 2) (by norm_num) n
      change n ≤ 2 ^ c at hle
      rw [hcz, pow_zero] at hle
      omega
    have hpred_lt : c - 1 < c := by omega
    have hpow_lt : 2 ^ (c - 1) < n := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hpred_lt
    have hpow_le : (2 : ℝ) ^ (c - 1) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (c - 1) ≤ n + 1)
    have hlog_pow : ((c - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n + 1) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (c - 1)) hpow_le
      rwa [Real.log_pow] at h1
    have hc_le : ((c - 1 : ℕ) : ℝ) ≤ Real.log (n + 1) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_pow
    have heq : ((Nat.clog 2 n + 1 : ℕ) : ℝ) = ((c - 1 : ℕ) : ℝ) + 2 := by
      have hnat : Nat.clog 2 n + 1 = (c - 1) + 2 := by dsimp [c]; omega
      rw [hnat]; push_cast; rfl
    rw [heq]
    calc ((c - 1 : ℕ) : ℝ) + 2 ≤ Real.log (n + 1) / Real.log 2 + 2 := by linarith
      _ ≤ Real.log (n + 1) / Real.log 2 + 2 * (Real.log (n + 1) / Real.log 2) := by linarith
      _ = (3 / Real.log 2) * Real.log (n + 1) := by ring

lemma asymptotic_gate_bound_54 (C_V : ℝ) (hCV : 0 < C_V) (K_V : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n K D q : ℕ), 1 ≤ n → 1 ≤ K → 2 * K + 1 ≤ D → D ≤ 2 ^ q →
        let s := Nat.clog 2 n + 1
        (2 * K : ℝ) ≤ C * K ∧
        C_V * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) +
          C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V +
          3 * (K : ℝ) * (s : ℝ) ≤
          C * (n : ℝ) * (Real.log (2 ^ q) + Real.log (n * D)) +
            C * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  let C₁ : ℝ := 4 * C_V / Real.log 2
  let C₂ : ℝ := C_V * (3 / Real.log 2) * (4 / Real.log 2) ^ K_V + 9 / Real.log 2
  let C : ℝ := max 2 (max C₁ C₂)
  refine ⟨C, by dsimp [C]; positivity, fun n K D q hn hK hD hq => ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · have h2C : (2 : ℝ) ≤ C := le_max_left _ _
    exact mul_le_mul_of_nonneg_right h2C (Nat.cast_nonneg K)
  · let s := Nat.clog 2 n + 1
    change C_V * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) +
        C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V +
        3 * (K : ℝ) * (s : ℝ) ≤
      C * (n : ℝ) * (Real.log (2 ^ q) + Real.log (n * D)) +
        C * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V
    have hD3 : 3 ≤ D := by omega
    have hnD3 : 3 ≤ n * D := by nlinarith
    have hlog2q_eq : Real.log ((2 : ℝ) ^ q) = (q : ℝ) * Real.log 2 := Real.log_pow 2 q
    have hq_le : (q : ℝ) ≤ (1 / Real.log 2) * Real.log (2 ^ q) := by
      rw [hlog2q_eq]; field_simp; rfl
    have hc_nD : ((Nat.clog 2 (n * D + 2) + 1 : ℕ) : ℝ) ≤ (4 / Real.log 2) * Real.log (n * D) := by
      simpa [Nat.cast_mul] using clog2_add_one_bound hnD3
    have hlog2q_nn : 0 ≤ Real.log (2 ^ q) := Real.log_nonneg (by
      exact_mod_cast (by have := Nat.one_le_two_pow (n := q); omega : 1 ≤ 2 ^ q))
    have hlognD_nn : 0 ≤ Real.log (n * D) := Real.log_nonneg (by
      exact_mod_cast (by omega : 1 ≤ n * D))
    have hterm1 : C_V * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) ≤
        C₁ * (n : ℝ) * (Real.log (2 ^ q) + Real.log (n * D)) := by
      have hsum : (q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ) ≤
          (4 / Real.log 2) * (Real.log (2 ^ q) + Real.log (n * D)) := by
        have hq4 : (1 / Real.log 2) * Real.log (2 ^ q) ≤ (4 / Real.log 2) * Real.log (2 ^ q) := by
          have : 1 / Real.log 2 ≤ 4 / Real.log 2 := div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le
          exact mul_le_mul_of_nonneg_right this hlog2q_nn
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hCV.le (Nat.cast_nonneg n))
      calc C_V * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ))
          ≤ C_V * (n : ℝ) * ((4 / Real.log 2) * (Real.log (2 ^ q) + Real.log (n * D))) := hmul
        _ = C₁ * (n : ℝ) * (Real.log (2 ^ q) + Real.log (n * D)) := by dsimp [C₁]; ring
    have hs_le : (s : ℝ) ≤ (3 / Real.log 2) * Real.log (n + 1) := s_bound_n_pos hn
    have h3_div_ge1 : (1 : ℝ) ≤ 3 / Real.log 2 := by
      rw [one_le_div hlog2_pos]; linarith
    have hKn : (n : ℝ) + (K : ℝ) * (s : ℝ) ≤ (3 / Real.log 2) * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) := by
      have hn_le : (n : ℝ) ≤ (3 / Real.log 2) * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right h3_div_ge1 (Nat.cast_nonneg n)
        linarith
      have hKs_le : (K : ℝ) * (s : ℝ) ≤ (3 / Real.log 2) * ((K : ℝ) * Real.log (n + 1)) := by
        have := mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg K)
        linarith
      linarith
    have hKn4 : 4 ≤ (K + 1) * (n + 1) := by nlinarith
    have hlogKn_gt1 : (1 : ℝ) < Real.log ((K + 1) * (n + 1)) := by
      have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hKn4 : (4 : ℝ) ≤ (K + 1) * (n + 1))
      exact lt_of_lt_of_le real_log_four_gt_one (by simpa [Nat.cast_mul, Nat.cast_add] using hle)
    have hclog_Kn : ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ≤
        (4 / Real.log 2) * Real.log ((K + 1) * (n + 1)) := by
      simpa [Nat.cast_mul, Nat.cast_add] using clog2_add_one_bound (by omega : 3 ≤ (K + 1) * (n + 1))
    have hclog_pow : ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V ≤
        (4 / Real.log 2) ^ K_V * Real.log ((K + 1) * (n + 1)) ^ K_V := by
      have h1 := pow_le_pow_left₀ (by positivity) hclog_Kn K_V
      rwa [mul_pow] at h1
    have hlog_n1_nn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by
      exact_mod_cast (by omega : 1 ≤ n + 1))
    have hbase_nn : 0 ≤ (n : ℝ) + (K : ℝ) * Real.log (n + 1) := by positivity
    have hlogpow_ge1 : (1 : ℝ) ≤ Real.log ((K + 1) * (n + 1)) ^ K_V :=
      one_le_pow₀ hlogKn_gt1.le
    have hterm2 : C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
          ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V ≤
        C_V * (3 / Real.log 2) * (4 / Real.log 2) ^ K_V *
          ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V := by
      have h1 : ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V ≤
          ((3 / Real.log 2) * ((n : ℝ) + (K : ℝ) * Real.log (n + 1))) *
            ((4 / Real.log 2) ^ K_V * Real.log ((K + 1) * (n + 1)) ^ K_V) :=
        mul_le_mul hKn hclog_pow (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hCV.le
      calc C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V
          = C_V * (((n : ℝ) + (K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V) := by ring
        _ ≤ C_V * (((3 / Real.log 2) * ((n : ℝ) + (K : ℝ) * Real.log (n + 1))) *
            ((4 / Real.log 2) ^ K_V * Real.log ((K + 1) * (n + 1)) ^ K_V)) := h2
        _ = C_V * (3 / Real.log 2) * (4 / Real.log 2) ^ K_V *
            ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V := by ring
    have hterm3 : 3 * (K : ℝ) * (s : ℝ) ≤
        (9 / Real.log 2) * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V := by
      have h1 : 3 * (K : ℝ) * (s : ℝ) ≤ (9 / Real.log 2) * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) := by
        have hKs := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 3 * (K : ℝ))
        have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        calc 3 * (K : ℝ) * (s : ℝ) ≤ 3 * (K : ℝ) * ((3 / Real.log 2) * Real.log (n + 1)) := hKs
          _ = (9 / Real.log 2) * ((K : ℝ) * Real.log (n + 1)) := by ring
          _ ≤ (9 / Real.log 2) * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) := by
              apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hlogpow_ge1 (by positivity : 0 ≤ (9 / Real.log 2) * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)))
      linarith
    have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC2 : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsum1 : C₁ * (n : ℝ) * (Real.log (2 ^ q) + Real.log (n * D)) ≤
        C * (n : ℝ) * (Real.log (2 ^ q) + Real.log (n * D)) := by
      have hnn : 0 ≤ (n : ℝ) * (Real.log (2 ^ q) + Real.log (n * D)) := mul_nonneg (Nat.cast_nonneg n) (add_nonneg hlog2q_nn hlognD_nn)
      have h := mul_le_mul_of_nonneg_right hC1 hnn
      linarith
    have hsum2 : C₂ * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V ≤
        C * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V := by
      have hnn : 0 ≤ ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V :=
        mul_nonneg hbase_nn (by positivity)
      have h := mul_le_mul_of_nonneg_right hC2 hnn
      linarith
    have h23 : C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
          ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V + 3 * (K : ℝ) * (s : ℝ) ≤
        C₂ * ((n : ℝ) + (K : ℝ) * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K_V := by
      dsimp [C₂]; linarith
    linarith

def embedCircuit54 {S : Set Gate} {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m) (c : Circuit S m₀) :
    Circuit S m :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans emb⟩

lemma embedCircuit54_size {S : Set Gate} {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m) (c : Circuit S m₀) :
    (embedCircuit54 emb c).size = c.size :=
  List.length_map _

lemma embedCircuit54_unitary {S : Set Gate} {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m) (c : Circuit S m₀) :
    (embedCircuit54 emb c).unitary = embedOp c.unitary emb := by
  unfold Circuit.unitary embedCircuit54
  induction c with
  | nil => simp [embedOp_one]
  | cons g gs ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one] at ih ⊢
    rw [ih, embedOp_mul, embedOp_embedOp]

private noncomputable def updateOn54 {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m) (d : Qubits m) :
    Qubits m₀ ↪ Qubits m where
  toFun x a := open Classical in if h : ∃ i, emb i = a then x (Classical.choose h) else d a
  inj' x₁ x₂ h := by
    classical
    funext i
    have hi := congrFun h (emb i)
    have hex : ∃ j, emb j = emb i := ⟨i, rfl⟩
    change (if h' : ∃ j, emb j = emb i then x₁ (Classical.choose h') else d (emb i)) =
      (if h' : ∃ j, emb j = emb i then x₂ (Classical.choose h') else d (emb i)) at hi
    rw [dif_pos hex, dif_pos hex, emb.injective (Classical.choose_spec hex)] at hi
    exact hi

private lemma updateOn54_comp {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m) (d : Qubits m)
    (x : Qubits m₀) : updateOn54 emb d x ∘ emb = x := by
  classical
  funext i
  have hex : ∃ j, emb j = emb i := ⟨i, rfl⟩
  change (if h' : ∃ j, emb j = emb i then x (Classical.choose h') else d (emb i)) = x i
  rw [dif_pos hex, emb.injective (Classical.choose_spec hex)]

private lemma updateOn54_off {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m) (d : Qubits m)
    (x : Qubits m₀) {a : Fin m} (ha : a ∉ Set.range emb) :
    updateOn54 emb d x a = d a := by
  classical
  have hnot : ¬ ∃ i, emb i = a := ha
  change (if h' : ∃ i, emb i = a then x (Classical.choose h') else d a) = d a
  rw [dif_neg hnot]

private lemma eq_updateOn54_of_agree {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m) {d u : Qubits m}
    (hu : ∀ a : Fin m, a ∉ Set.range emb → u a = d a) :
    u = updateOn54 emb d (u ∘ emb) := by
  classical
  funext a
  by_cases ha : a ∈ Set.range emb
  · obtain ⟨i, rfl⟩ := ha
    exact (congrFun (updateOn54_comp emb d (u ∘ emb)) i).symm
  · rw [updateOn54_off emb d _ ha, hu a ha]

lemma act_embedOp_embedPartAndDeg54 {m₀ m : ℕ} (emb : Fin m₀ ↪ Fin m)
    (U : Matrix (Qubits m₀) (Qubits m₀) ℂ) (ψ : EuclideanSpace ℂ (Qubits m₀)) (d : Qubits m) :
    act (embedOp U emb) (embedPartAndDeg54 emb ψ d) = embedPartAndDeg54 emb (act U ψ) d := by
  classical
  ext z
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply,
    embedPartAndDeg54_apply]
  by_cases hz : ∀ a : Fin m, a ∉ Set.range emb → z a = d a
  · rw [if_pos hz]
    have hsub : (∑ u : Qubits m,
          (if ∀ a, a ∉ Set.range emb → z a = u a then U (z ∘ emb) (u ∘ emb) else 0) *
          (if ∀ a, a ∉ Set.range emb → u a = d a then ψ (fun i => u (emb i)) else 0)) =
        ∑ u ∈ Finset.univ.image (updateOn54 emb d),
          (if ∀ a, a ∉ Set.range emb → z a = u a then U (z ∘ emb) (u ∘ emb) else 0) *
          (if ∀ a, a ∉ Set.range emb → u a = d a then ψ (fun i => u (emb i)) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro u _ hu
      by_cases hud : ∀ a, a ∉ Set.range emb → u a = d a
      · exfalso; apply hu; rw [Finset.mem_image]
        exact ⟨u ∘ emb, Finset.mem_univ _, (eq_updateOn54_of_agree emb hud).symm⟩
      · rw [if_neg hud, mul_zero]
    change (∑ u : Qubits m,
          (if ∀ a, a ∉ Set.range emb → z a = u a then U (z ∘ emb) (u ∘ emb) else 0) *
          (if ∀ a, a ∉ Set.range emb → u a = d a then ψ (fun i => u (emb i)) else 0)) = _
    rw [hsub, Finset.sum_image (fun x₁ _ x₂ _ h => (updateOn54 emb d).injective h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ a, a ∉ Set.range emb → z a = updateOn54 emb d x a := fun a ha => by
      rw [hz a ha, updateOn54_off emb d x ha]
    have h2 : ∀ a, a ∉ Set.range emb → updateOn54 emb d x a = d a := fun a ha =>
      updateOn54_off emb d x ha
    rw [if_pos h1, if_pos h2]
    have hcomp : (fun i => updateOn54 emb d x (emb i)) = x := updateOn54_comp emb d x
    rw [hcomp, updateOn54_comp]
    rfl
  · rw [if_neg hz]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : ∀ a, a ∉ Set.range emb → z a = u a
    · have h2 : ¬ ∀ a, a ∉ Set.range emb → u a = d a := fun h2 =>
        hz fun a ha => (h1 a ha).trans (h2 a ha)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

def occEmb54 (nq e_occ e_sym : ℕ) : Fin (nq + e_occ) ↪ Fin (nq + (e_occ + e_sym)) where
  toFun i := ⟨i.1, by omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

@[simp] lemma occEmb54_apply (nq e_occ e_sym : ℕ) (i : Fin (nq + e_occ)) :
    (occEmb54 nq e_occ e_sym i).1 = i.1 := rfl

def ancSymEmb54 (nq e_occ e_sym : ℕ) : Fin e_sym ↪ Fin (nq + (e_occ + e_sym)) where
  toFun j := ⟨nq + e_occ + j.1, by omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

@[simp] lemma ancSymEmb54_apply (nq e_occ e_sym : ℕ) (j : Fin e_sym) :
    (ancSymEmb54 nq e_occ e_sym j).1 = nq + e_occ + j.1 := rfl

def symEmb54 {nq e_occ e_sym K s : ℕ}
    (partEmb_occ : Fin (2 * K * s) ↪ Fin (nq + e_occ)) :
    Fin (2 * K * s + e_sym) ↪ Fin (nq + (e_occ + e_sym)) where
  toFun := Fin.addCases (partEmb_occ.trans (occEmb54 nq e_occ e_sym)) (ancSymEmb54 nq e_occ e_sym)
  inj' := by
    intro x y h
    induction x using Fin.addCases <;> induction y using Fin.addCases
    · simp only [Fin.addCases_left] at h
      rw [(partEmb_occ.trans (occEmb54 nq e_occ e_sym)).injective h]
    · simp only [Fin.addCases_left, Fin.addCases_right] at h
      have hv := congrArg Fin.val h
      rename_i i₁ j₂
      have hlt := (partEmb_occ i₁).isLt
      change (partEmb_occ i₁).1 = nq + e_occ + j₂.1 at hv
      omega
    · simp only [Fin.addCases_right, Fin.addCases_left] at h
      have hv := congrArg Fin.val h
      rename_i j₁ i₂
      have hlt := (partEmb_occ i₂).isLt
      change nq + e_occ + j₁.1 = (partEmb_occ i₂).1 at hv
      omega
    · simp only [Fin.addCases_right] at h
      rw [(ancSymEmb54 nq e_occ e_sym).injective h]

@[simp] lemma symEmb54_castAdd {nq e_occ e_sym K s : ℕ}
    (partEmb_occ : Fin (2 * K * s) ↪ Fin (nq + e_occ)) (i : Fin (2 * K * s)) :
    symEmb54 (e_sym := e_sym) partEmb_occ (Fin.castAdd e_sym i) =
      occEmb54 nq e_occ e_sym (partEmb_occ i) := by
  change Fin.addCases (partEmb_occ.trans (occEmb54 nq e_occ e_sym))
      (ancSymEmb54 nq e_occ e_sym) (Fin.castAdd e_sym i) =
    occEmb54 nq e_occ e_sym (partEmb_occ i)
  exact Fin.addCases_left i

@[simp] lemma symEmb54_natAdd {nq e_occ e_sym K s : ℕ}
    (partEmb_occ : Fin (2 * K * s) ↪ Fin (nq + e_occ)) (j : Fin e_sym) :
    symEmb54 (e_sym := e_sym) partEmb_occ (Fin.natAdd (2 * K * s) j) =
      ancSymEmb54 nq e_occ e_sym j := by
  change Fin.addCases (partEmb_occ.trans (occEmb54 nq e_occ e_sym))
      (ancSymEmb54 nq e_occ e_sym) (Fin.natAdd (2 * K * s) j) =
    ancSymEmb54 nq e_occ e_sym j
  exact Fin.addCases_right j

def degState54 (nq e_occ e_sym : ℕ) (degState_occ : ℕ → Qubits (nq + e_occ)) (k : ℕ) :
    Qubits (nq + (e_occ + e_sym)) :=
  fun a => if h : a.1 < nq + e_occ then degState_occ k ⟨a.1, h⟩ else false

lemma padKet_eq_embedPartAndDeg54_occ (nq e_occ e_sym : ℕ) (ψ : EuclideanSpace ℂ (Qubits nq)) :
    padKet (e_occ + e_sym) ψ =
      embedPartAndDeg54 (occEmb54 nq e_occ e_sym) (padKet e_occ ψ) (fun _ => false) := by
  ext z
  simp only [padKet, embedPartAndDeg54_apply]
  have hiff : (∀ j : Fin (e_occ + e_sym), z (Fin.natAdd nq j) = false) ↔
      (∀ a : Fin (nq + (e_occ + e_sym)),
        a ∉ Set.range (occEmb54 nq e_occ e_sym) → z a = false) ∧
      (∀ j : Fin e_occ, z (occEmb54 nq e_occ e_sym (Fin.natAdd nq j)) = false) := by
    constructor
    · intro h
      refine ⟨fun a ha => ?_, fun j => ?_⟩
      · have hge : nq + e_occ ≤ a.1 := by
          by_contra hlt
          exact ha ⟨⟨a.1, by omega⟩, Fin.ext rfl⟩
        have hlt := a.isLt
        have ha_eq : a = Fin.natAdd nq ⟨a.1 - nq, by omega⟩ := by ext; simp; omega
        rw [ha_eq]
        exact h _
      · have hj_eq : occEmb54 nq e_occ e_sym (Fin.natAdd nq j) =
            Fin.natAdd nq ⟨j.1, by omega⟩ := by ext; simp
        rw [hj_eq]
        exact h _
    · rintro ⟨hout, hin⟩ j
      by_cases hj : j.1 < e_occ
      · have hj_eq : Fin.natAdd nq j =
            occEmb54 nq e_occ e_sym (Fin.natAdd nq ⟨j.1, hj⟩) := by
          ext; simp
        rw [hj_eq]
        exact hin _
      · apply hout
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        change i.1 = nq + j.1 at hv
        omega
  by_cases hall : ∀ j : Fin (e_occ + e_sym), z (Fin.natAdd nq j) = false
  · obtain ⟨hout, hin⟩ := hiff.mp hall
    rw [if_pos hall, if_pos hout, if_pos hin]
    exact congrArg (WithLp.ofLp ψ) (funext fun i => by
      have hi : Fin.castAdd (e_occ + e_sym) i =
          occEmb54 nq e_occ e_sym (Fin.castAdd e_occ i) := by ext; simp
      rw [hi])
  · rw [if_neg hall]
    by_cases hout : ∀ a, a ∉ Set.range (occEmb54 nq e_occ e_sym) → z a = false
    · rw [if_pos hout]
      have hin : ¬ ∀ j : Fin e_occ, z (occEmb54 nq e_occ e_sym (Fin.natAdd nq j)) = false :=
        fun hin => hall (hiff.mpr ⟨hout, hin⟩)
      rw [if_neg hin]
    · rw [if_neg hout]

lemma embedPartAndDeg54_occ_part {nq e_occ e_sym N : ℕ}
    (partEmb_occ : Fin N ↪ Fin (nq + e_occ))
    (ψ : EuclideanSpace ℂ (Qubits N)) (degState_occ : ℕ → Qubits (nq + e_occ)) (k : ℕ) :
    embedPartAndDeg54 (occEmb54 nq e_occ e_sym)
        (embedPartAndDeg54 partEmb_occ ψ (degState_occ k)) (fun _ => false) =
      embedPartAndDeg54 (partEmb_occ.trans (occEmb54 nq e_occ e_sym))
        ψ (degState54 nq e_occ e_sym degState_occ k) := by
  ext z
  simp only [embedPartAndDeg54_apply]
  let partEmb := partEmb_occ.trans (occEmb54 nq e_occ e_sym)
  let d := degState54 nq e_occ e_sym degState_occ k
  have hiff : ((∀ a, a ∉ Set.range (occEmb54 nq e_occ e_sym) → z a = false) ∧
        (∀ b, b ∉ Set.range partEmb_occ → z (occEmb54 nq e_occ e_sym b) = degState_occ k b)) ↔
      (∀ a, a ∉ Set.range partEmb → z a = d a) := by
    constructor
    · rintro ⟨hout, hin⟩ a ha
      by_cases ha_occ : a ∈ Set.range (occEmb54 nq e_occ e_sym)
      · obtain ⟨b, rfl⟩ := ha_occ
        have hb : b ∉ Set.range partEmb_occ := fun ⟨i, hi⟩ => ha ⟨i, by simp [partEmb, hi]⟩
        have hd : d (occEmb54 nq e_occ e_sym b) = degState_occ k b := by
          simp [d, degState54, b.isLt]
        rw [hd]
        exact hin b hb
      · have hnot_lt : ¬ a.1 < nq + e_occ := fun hlt =>
          ha_occ ⟨⟨a.1, hlt⟩, Fin.ext rfl⟩
        have hd : d a = false := by simp [d, degState54, hnot_lt]
        rw [hd]
        exact hout a ha_occ
    · intro hall
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · have ha_part : a ∉ Set.range partEmb := fun ⟨i, hi⟩ => ha ⟨partEmb_occ i, hi⟩
        have hnot_lt : ¬ a.1 < nq + e_occ := fun hlt => ha ⟨⟨a.1, hlt⟩, Fin.ext rfl⟩
        have hd : d a = false := by simp [d, degState54, hnot_lt]
        rw [← hd]
        exact hall a ha_part
      · have hb_part : occEmb54 nq e_occ e_sym b ∉ Set.range partEmb := by
          rintro ⟨i, hi⟩
          exact hb ⟨i, (occEmb54 nq e_occ e_sym).injective hi⟩
        have hd : d (occEmb54 nq e_occ e_sym b) = degState_occ k b := by
          simp [d, degState54, b.isLt]
        rw [← hd]
        exact hall (occEmb54 nq e_occ e_sym b) hb_part
  by_cases hout : ∀ a, a ∉ Set.range (occEmb54 nq e_occ e_sym) → z a = false
  · rw [if_pos hout]
    by_cases hin : ∀ b, b ∉ Set.range partEmb_occ → z (occEmb54 nq e_occ e_sym b) = degState_occ k b
    · rw [if_pos hin, if_pos (hiff.mp ⟨hout, hin⟩)]
      rfl
    · rw [if_neg hin, if_neg (fun h => hin (hiff.mpr h).2)]
  · rw [if_neg hout, if_neg (fun h => hout (hiff.mpr h).1)]

lemma embedPartAndDeg54_part_eq_sym {nq e_occ e_sym K s : ℕ}
    (partEmb_occ : Fin (2 * K * s) ↪ Fin (nq + e_occ))
    (ψ : EuclideanSpace ℂ (Qubits (2 * K * s)))
    (degState_occ : ℕ → Qubits (nq + e_occ)) (k : ℕ) :
    embedPartAndDeg54 (partEmb_occ.trans (occEmb54 nq e_occ e_sym))
        ψ (degState54 nq e_occ e_sym degState_occ k) =
      embedPartAndDeg54 (symEmb54 (e_sym := e_sym) partEmb_occ)
        (padKet e_sym ψ) (degState54 nq e_occ e_sym degState_occ k) := by
  ext z
  simp only [embedPartAndDeg54_apply, padKet]
  let partEmb := partEmb_occ.trans (occEmb54 nq e_occ e_sym)
  let sEmb := symEmb54 (e_sym := e_sym) partEmb_occ
  let d := degState54 nq e_occ e_sym degState_occ k
  have hd_anc : ∀ j : Fin e_sym, d (ancSymEmb54 nq e_occ e_sym j) = false := fun j => by
    have hnot : ¬ (nq + e_occ + j.1 < nq + e_occ) := by omega
    simp [d, degState54, hnot]
  have hiff : (∀ a, a ∉ Set.range partEmb → z a = d a) ↔
      (∀ a, a ∉ Set.range sEmb → z a = d a) ∧
      (∀ j : Fin e_sym, z (sEmb (Fin.natAdd (2 * K * s) j)) = false) := by
    constructor
    · intro h
      refine ⟨fun a ha => h a ?_, fun j => ?_⟩
      · rintro ⟨i, hi⟩
        exact ha ⟨Fin.castAdd e_sym i, by simp [sEmb, ← hi, partEmb]⟩
      · rw [show sEmb (Fin.natAdd (2 * K * s) j) = ancSymEmb54 nq e_occ e_sym j from
            symEmb54_natAdd partEmb_occ j, ← hd_anc j]
        apply h
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        have hlt := (partEmb_occ i).isLt
        change (partEmb_occ i).1 = nq + e_occ + j.1 at hv
        omega
    · rintro ⟨hout, hin⟩ a ha
      by_cases ha_sym : a ∈ Set.range sEmb
      · obtain ⟨u, rfl⟩ := ha_sym
        induction u using Fin.addCases with
        | left i =>
          exfalso; apply ha; exact ⟨i, by simp [sEmb, partEmb]⟩
        | right j =>
          rw [show sEmb (Fin.natAdd (2 * K * s) j) = ancSymEmb54 nq e_occ e_sym j from
              symEmb54_natAdd partEmb_occ j, hd_anc j, ← symEmb54_natAdd partEmb_occ j]
          exact hin j
      · exact hout a ha_sym
  by_cases hall : ∀ a, a ∉ Set.range partEmb → z a = d a
  · obtain ⟨hout, hin⟩ := hiff.mp hall
    rw [if_pos hall, if_pos hout, if_pos hin]
    exact congrArg (WithLp.ofLp ψ) (funext fun i => by simp)
  · rw [if_neg hall]
    by_cases hout : ∀ a, a ∉ Set.range sEmb → z a = d a
    · rw [if_pos hout]
      have hin : ¬ ∀ j : Fin e_sym, z (sEmb (Fin.natAdd (2 * K * s) j)) = false :=
        fun hin => hall (hiff.mpr ⟨hout, hin⟩)
      rw [if_neg hin]
    · rw [if_neg hout]

lemma exists_witness_54
    (C_occ : ℝ) (hC_occ : 0 < C_occ) (K_occ : ℕ)
    (hocc : ∀ (n K D q : ℕ), 1 ≤ n → 1 ≤ K → 2 * K + 1 ≤ D → D ≤ 2 ^ q →
      let s := Nat.clog 2 n + 1
      ∃ (e_occ : ℕ) (partEmb_occ : Fin (2 * K * s) ↪ Fin (n * q + e_occ))
        (degState_occ : ℕ → Qubits (n * q + e_occ))
        (V_occ : Circuit gates12 (n * q + e_occ)),
        (V_occ.size : ℝ) ≤ C_occ * n * (q + Nat.clog 2 (n * D + 2) + 1) +
          C_occ * (n + K * s) * (Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1) ^ K_occ ∧
        ∀ (α : Fin n → ℕ) (_hk : K ≤ ∑ i, α i ∧ ∑ i, α i ≤ 2 * K),
          ∃ l : Fin (2 * K) → Fin (n + 1),
            Monotone l ∧
            (∀ i : Fin n, (Finset.univ.filter fun p => l p = ⟨i.1, by omega⟩).card = α i) ∧
            (Finset.univ.filter fun p => l p = ⟨n, Nat.lt_succ_self n⟩).card = 2 * K - ∑ i, α i ∧
            act V_occ.unitary (padKet e_occ (ket (flatReg n q fun i => natToBits q (α i)))) =
              embedPartAndDeg54 partEmb_occ
                (ket (flatReg (2 * K) s fun p => particleSym54 n s (l p)))
                (degState_occ (∑ i, α i)))
    (C_sym : ℝ) (hC_sym : 0 < C_sym) (K_sym : ℕ)
    (hsym : ∀ (n K : ℕ), 1 ≤ n → 1 ≤ K →
      let s := Nat.clog 2 n + 1
      ∃ (e_sym : ℕ) (V_sym : Circuit gates12 (2 * K * s + e_sym)),
        ((V_sym.size : ℕ) : ℝ) ≤
          C_sym * ((K * s : ℕ) : ℝ) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_sym ∧
        ∀ (α : Fin n → ℕ) (hk : K ≤ ∑ i, α i ∧ ∑ i, α i ≤ 2 * K)
          (l : Fin (2 * K) → Fin (n + 1)),
          Monotone l →
          (∀ i : Fin n, (Finset.univ.filter fun p => l p = ⟨i.1, by omega⟩).card = α i) →
          (Finset.univ.filter fun p => l p = ⟨n, Nat.lt_succ_self n⟩).card = 2 * K - ∑ i, α i →
          act V_sym.unitary (padKet e_sym (ket (flatReg (2 * K) s fun p => particleSym54 n s (l p)))) =
            padKet e_sym (multinomKet54 n s K α hk)) :
    ∃ C_V : ℝ, 0 < C_V ∧ ∃ K_V : ℕ, ∀ (n K D q : ℕ), 1 ≤ n → 1 ≤ K → 2 * K + 1 ≤ D → D ≤ 2 ^ q →
      let s := Nat.clog 2 n + 1
      ∃ (e : ℕ) (V : Circuit gates12 (n * q + e))
        (partEmb : Fin (2 * K * s) ↪ Fin (n * q + e))
        (degState : ℕ → Qubits (n * q + e)),
        (V.size : ℝ) ≤ C_V * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) +
          C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V ∧
        ∀ (α : Fin n → ℕ) (hk : K ≤ ∑ i, α i ∧ ∑ i, α i ≤ 2 * K),
          act V.unitary (padKet e (ket (flatReg n q fun i => natToBits q (α i)))) =
            embedPartAndDeg54 partEmb (multinomKet54 n s K α hk) (degState (∑ i, α i)) := by
  let C_V : ℝ := C_occ + C_sym
  let K_V : ℕ := max K_occ K_sym
  refine ⟨C_V, by positivity, K_V, fun n K D q hn hK hD hq => ?_⟩
  let s : ℕ := Nat.clog 2 n + 1
  obtain ⟨e_occ, partEmb_occ, degState_occ, V_occ, hVocc_size, hVocc_act⟩ :=
    hocc n K D q hn hK hD hq
  obtain ⟨e_sym, V_sym, hVsym_size, hVsym_act⟩ := hsym n K hn hK
  let occEmb := occEmb54 (n * q) e_occ e_sym
  let sEmb := symEmb54 (e_sym := e_sym) partEmb_occ
  let partEmb := partEmb_occ.trans occEmb
  let V : Circuit gates12 (n * q + (e_occ + e_sym)) :=
    embedCircuit54 occEmb V_occ ++ embedCircuit54 sEmb V_sym
  let degState := degState54 (n * q) e_occ e_sym degState_occ
  refine ⟨e_occ + e_sym, V, partEmb, degState, ?_, ?_⟩
  · have hVsize : (V.size : ℝ) = (V_occ.size : ℝ) + (V_sym.size : ℝ) := by
      dsimp only [V]
      change (((embedCircuit54 occEmb V_occ ++ embedCircuit54 sEmb V_sym).length : ℕ) : ℝ) = _
      rw [List.length_append]
      have h1 : (embedCircuit54 occEmb V_occ).length = V_occ.size := embedCircuit54_size _ _
      have h2 : (embedCircuit54 sEmb V_sym).length = V_sym.size := embedCircuit54_size _ _
      rw [h1, h2]
      push_cast; rfl
    have hlog_ge1 : (1 : ℝ) ≤ (Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) := by
      exact_mod_cast Nat.succ_pos _
    have hpow_occ : ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_occ ≤
        ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V :=
      pow_le_pow_right₀ hlog_ge1 (le_max_left _ _)
    have hpow_sym : ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_sym ≤
        ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V :=
      pow_le_pow_right₀ hlog_ge1 (le_max_right _ _)
    have hocc_norm : (V_occ.size : ℝ) ≤
        C_occ * (n : ℝ) * ((q : ℝ) + ((Nat.clog 2 (n * D + 2) + 1 : ℕ) : ℝ)) +
        C_occ * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
          ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_occ := by
      simpa [s, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_assoc] using hVocc_size
    have hocc' : (V_occ.size : ℝ) ≤ C_occ * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) +
        C_occ * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
          ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V := by
      have hmul : C_occ * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_occ ≤
          C_occ * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V :=
        mul_le_mul_of_nonneg_left hpow_occ (by positivity)
      linarith
    have hsym_norm : (V_sym.size : ℝ) ≤
        C_sym * ((K : ℝ) * (s : ℝ)) *
          ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_sym := by
      simpa [s, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hVsym_size
    have hsym' : (V_sym.size : ℝ) ≤ C_sym * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
        ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V := by
      have hKs_le : (K : ℝ) * (s : ℝ) ≤ (n : ℝ) + (K : ℝ) * (s : ℝ) := by
        have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have h1 : C_sym * ((K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_sym ≤
          C_sym * ((n : ℝ) + (K : ℝ) * (s : ℝ)) *
            ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKs_le hC_sym.le) hpow_sym (by positivity) (by positivity)
      exact le_trans hsym_norm h1
    have hnq_nn : 0 ≤ (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) := by positivity
    have hfirst : C_occ * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) ≤
        C_V * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) := by
      have hC : C_occ ≤ C_V := by dsimp [C_V]; linarith
      have := mul_le_mul_of_nonneg_right hC hnq_nn
      linarith
    rw [hVsize]
    dsimp [C_V] at hfirst ⊢
    linarith
  · intro α hk
    obtain ⟨l, hl_mono, hl_occ, hl_blank, hVocc_ket⟩ := hVocc_act α hk
    have hVsym_ket := hVsym_act α hk l hl_mono hl_occ hl_blank
    have hunit : V.unitary = embedOp V_sym.unitary sEmb * embedOp V_occ.unitary occEmb := by
      dsimp only [V]
      rw [circuit_unitary_append, embedCircuit54_unitary, embedCircuit54_unitary]
    rw [hunit, act_mul, padKet_eq_embedPartAndDeg54_occ, act_embedOp_embedPartAndDeg54,
      hVocc_ket, embedPartAndDeg54_occ_part, embedPartAndDeg54_part_eq_sym,
      act_embedOp_embedPartAndDeg54, hVsym_ket, ← embedPartAndDeg54_part_eq_sym]

end Aux_Thm54


set_option autoImplicit false

namespace S5A

open QAlgorithms QuantumLTF.Membership.Supplement Thm49Primitives
open scoped ComplexConjugate

/-- agreement outside the output wires (as in `measChannelOut`). -/
def Agr {m o : ℕ} (out : Fin o ↪ Fin m) (z z' : Qubits m) : Prop :=
  ∀ j : Fin m, (∀ i : Fin o, out i ≠ j) → z j = z' j

lemma sum_expand {m : ℕ} (p : Qubits m → Prop) [DecidablePred p] (Φ : Qubits m → ℂ)
    (g : Qubits m → Qubits m)
    (c : Qubits m → Qubits m → Prop) [DecidableRel c] :
    (∑ z : Qubits m, ∑ z' : Qubits m,
      if c z z' then (∑ x : Qubits m, if p x ∧ g x = z then Φ x else 0) *
        conj (∑ x' : Qubits m, if p x' ∧ g x' = z' then Φ x' else 0) else 0) =
    ∑ x : Qubits m, ∑ x' : Qubits m,
      if p x ∧ p x' then (if c (g x) (g x') then Φ x * conj (Φ x') else 0) else 0 := by
  classical
  have h1 : ∀ z z' : Qubits m,
      (if c z z' then (∑ x : Qubits m, if p x ∧ g x = z then Φ x else 0) *
        conj (∑ x' : Qubits m, if p x' ∧ g x' = z' then Φ x' else 0) else 0) =
      ∑ x : Qubits m, ∑ x' : Qubits m,
        if g x = z ∧ g x' = z' then
          (if p x ∧ p x' then (if c z z' then Φ x * conj (Φ x') else 0) else 0) else 0 := by
    intro z z'
    by_cases hc : c z z'
    · simp only [if_pos hc, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      by_cases h1 : g x = z <;> by_cases h2 : g x' = z' <;> by_cases h3 : p x <;>
        by_cases h4 : p x' <;> simp [h1, h2, h3, h4]
    · simp [hc]
  simp_rw [h1]
  calc _ = ∑ z : Qubits m, ∑ x : Qubits m, ∑ z' : Qubits m, ∑ x' : Qubits m,
        if g x = z ∧ g x' = z' then
          (if p x ∧ p x' then (if c z z' then Φ x * conj (Φ x') else 0) else 0) else 0 :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ x : Qubits m, ∑ z : Qubits m, ∑ z' : Qubits m, ∑ x' : Qubits m,
        if g x = z ∧ g x' = z' then
          (if p x ∧ p x' then (if c z z' then Φ x * conj (Φ x') else 0) else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ x : Qubits m, ∑ z : Qubits m, ∑ x' : Qubits m, ∑ z' : Qubits m,
        if g x = z ∧ g x' = z' then
          (if p x ∧ p x' then (if c z z' then Φ x * conj (Φ x') else 0) else 0) else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ x : Qubits m, ∑ x' : Qubits m, ∑ z : Qubits m, ∑ z' : Qubits m,
        if g x = z ∧ g x' = z' then
          (if p x ∧ p x' then (if c z z' then Φ x * conj (Φ x') else 0) else 0) else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single (g x)]
      · rw [Finset.sum_eq_single (g x')]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h

lemma mulVec_entry {m : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (v : Qubits m → ℂ)
    (f : Qubits m → Qubits m)
    (hM : ∀ x, v x ≠ 0 → ∀ z, M z x = if z = f x then 1 else 0) (z : Qubits m) :
    Matrix.mulVec M v z = ∑ x : Qubits m, if f x = z then v x else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : v x = 0
  · simp [hx]
  · rw [hM x hx z]
    by_cases hgz : f x = z
    · simp [hgz]
    · simp [Ne.symm hgz, hgz]

theorem coherent_eq_measured {m r o : ℕ}
    (V0 G : Matrix (Qubits m) (Qubits m) ℂ) (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ)
    (meas : Fin r ↪ Fin m) (out : Fin o ↪ Fin m) (emb0 : Fin 0 ↪ Fin m)
    (ψ : EuclideanSpace ℂ (Qubits m))
    (g : Qubits m → Qubits m) (h : Qubits r → Qubits m → Qubits m)
    (hG : ∀ x, (act V0 ψ) x ≠ 0 → ∀ z, G z x = if z = g x then 1 else 0)
    (hW : ∀ x, (act V0 ψ) x ≠ 0 → ∀ z, W (x ∘ meas) z x = if z = h (x ∘ meas) x then 1 else 0)
    (H1 : ∀ x, (act V0 ψ) x ≠ 0 → (g x) ∘ out = (h (x ∘ meas) x) ∘ out)
    (H2 : ∀ x x', (act V0 ψ) x ≠ 0 → (act V0 ψ) x' ≠ 0 → Agr out (g x) (g x') →
      x ∘ meas = x' ∘ meas)
    (H3 : ∀ x x', (act V0 ψ) x ≠ 0 → (act V0 ψ) x' ≠ 0 → x ∘ meas = x' ∘ meas →
      (Agr out (g x) (g x') ↔ Agr out (h (x ∘ meas) x) (h (x ∘ meas) x'))) :
    measChannelOut (G * V0) (fun _ : Qubits 0 => 1) emb0 out ψ =
      measChannelOut V0 W meas out ψ := by
  classical
  generalize hΦ : (fun x => (act V0 ψ) x) = Φ at hG hW H1 H2 H3
  have hΦx : ∀ x, (act V0 ψ) x = Φ x := fun x => by rw [← hΦ]
  simp only [hΦx] at hG hW H1 H2 H3
  ext y y'
  simp only [measChannelOut, Matrix.of_apply]
  have hz0 : ∀ z' : Qubits m, z' ∘ emb0 = (fun i : Fin 0 => i.elim0) := fun z' =>
    funext fun i => i.elim0
  rw [Fintype.sum_unique]
  have hφL : ∀ (t0 : Qubits 0) (z : Qubits m),
      Matrix.mulVec (1 : Matrix (Qubits m) (Qubits m) ℂ)
        (fun z' => if z' ∘ emb0 = t0 then (act (G * V0) ψ) z' else 0) z =
      ∑ x : Qubits m, if True ∧ g x = z then Φ x else 0 := by
    intro t0 z
    have hd : t0 = (fun i : Fin 0 => i.elim0) := Subsingleton.elim _ _
    simp only [hd, hz0, if_true, Matrix.one_mulVec]
    rw [act_mul]
    change Matrix.mulVec G (act V0 ψ).ofLp z = _
    have hv : (act V0 ψ).ofLp = Φ := funext hΦx
    rw [hv, mulVec_entry G Φ g (fun x hx z => hG x hx z) z]
    simp
  have hφR : ∀ (t : Qubits r) (z : Qubits m),
      Matrix.mulVec (W t)
        (fun z' => if z' ∘ meas = t then (act V0 ψ) z' else 0) z =
      ∑ x : Qubits m, if x ∘ meas = t ∧ h t x = z then Φ x else 0 := by
    intro t z
    rw [mulVec_entry (W t) _ (h t)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxt : x ∘ meas = t
      · simp [hxt, hΦx]
      · simp [hxt]
    · intro x hx z
      by_cases hxt : x ∘ meas = t
      · subst hxt
        have : Φ x ≠ 0 := by simpa [hΦx] using hx
        exact hW x this z
      · simp [hxt] at hx
  simp only [hφL, hφR]
  have hE := sum_expand (fun _ => True) Φ g
    (fun z z' => z ∘ out = y ∧ z' ∘ out = y' ∧ Agr out z z')
  have hE2 : ∀ t : Qubits r, (∑ z : Qubits m, ∑ z' : Qubits m,
      if z ∘ out = y ∧ z' ∘ out = y' ∧ Agr out z z' then
        (∑ x : Qubits m, if x ∘ meas = t ∧ h t x = z then Φ x else 0) *
        conj (∑ x : Qubits m, if x ∘ meas = t ∧ h t x = z' then Φ x else 0) else 0) =
      ∑ x : Qubits m, ∑ x' : Qubits m,
        if x ∘ meas = t ∧ x' ∘ meas = t then
          (if (h t x) ∘ out = y ∧ (h t x') ∘ out = y' ∧ Agr out (h t x) (h t x')
            then Φ x * conj (Φ x') else 0) else 0 :=
    fun t => sum_expand (fun x => x ∘ meas = t) Φ (h t)
      (fun z z' => z ∘ out = y ∧ z' ∘ out = y' ∧ Agr out z z')
  transitivity (∑ x : Qubits m, ∑ x' : Qubits m, if True ∧ True then
      (if (g x) ∘ out = y ∧ (g x') ∘ out = y' ∧ Agr out (g x) (g x') then Φ x * conj (Φ x') else 0)
      else 0)
  · convert hE <;> exact Iff.rfl
  transitivity (∑ t : Qubits r, ∑ z : Qubits m, ∑ z' : Qubits m,
      if z ∘ out = y ∧ z' ∘ out = y' ∧ Agr out z z' then
        (∑ x : Qubits m, if x ∘ meas = t ∧ h t x = z then Φ x else 0) *
        conj (∑ x : Qubits m, if x ∘ meas = t ∧ h t x = z' then Φ x else 0) else 0)
  swap
  · convert rfl <;> exact Iff.rfl
  refine Eq.trans ?_ (Finset.sum_congr rfl fun t _ => (hE2 t).symm)
  have hsw : (∑ t : Qubits r, ∑ x : Qubits m, ∑ x' : Qubits m,
        if x ∘ meas = t ∧ x' ∘ meas = t then
          (if (h t x) ∘ out = y ∧ (h t x') ∘ out = y' ∧ Agr out (h t x) (h t x')
            then Φ x * conj (Φ x') else 0) else 0) =
      ∑ x : Qubits m, ∑ x' : Qubits m, ∑ t : Qubits r,
        if x ∘ meas = t ∧ x' ∘ meas = t then
          (if (h t x) ∘ out = y ∧ (h t x') ∘ out = y' ∧ Agr out (h t x) (h t x')
            then Φ x * conj (Φ x') else 0) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [hsw]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (x ∘ meas)]
  · by_cases hx : Φ x = 0
    · simp [hx]
    by_cases hx' : Φ x' = 0
    · simp [hx']
    by_cases hmeq : x ∘ meas = x' ∘ meas
    · simp only [true_and, hmeq, and_self, if_true]
      rw [← hmeq]
      have h1 := H1 x hx
      have h1' := H1 x' hx'
      rw [← hmeq] at h1'
      have h3 := H3 x x' hx hx' hmeq
      by_cases hc : (g x) ∘ out = y ∧ (g x') ∘ out = y' ∧ Agr out (g x) (g x')
      · rw [if_pos hc, if_pos]
        refine ⟨?_, ?_, h3.mp hc.2.2⟩
        · rw [← h1]; exact hc.1
        · rw [← h1']; exact hc.2.1
      · rw [if_neg hc, if_neg]
        rintro ⟨c1, c2, c3⟩
        exact hc ⟨by rw [h1]; exact c1, by rw [h1']; exact c2, h3.mpr c3⟩
    · have hnc : ¬ ((g x) ∘ out = y ∧ (g x') ∘ out = y' ∧ Agr out (g x) (g x')) :=
        fun hc => hmeq (H2 x x' hx hx' hc.2.2)
      simp only [true_and, if_true, if_neg hnc]
      rw [if_neg]
      exact fun hh => hmeq hh.symm
  · intro t _ ht
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact ht h1.symm
  · intro h; exact absurd (Finset.mem_univ _) h

end S5A


set_option autoImplicit false

namespace S5B

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives
  Thm410Router Cslib.BitonicSort

/-- key of a Boolean flag: `false ↦ 0` (non-blank first), `true ↦ 1`. -/
def key0 (b : Bool) : ℕ := if b then 1 else 0

lemma key0_mono : Monotone key0 := by
  intro a b h
  cases a <;> cases b <;> first | exact absurd h (by decide) | simp [key0]

variable (R : BitonicRouting54) (d : ℕ)
include R

/-- The index map of the sort determined by the Boolean flag pattern `p`. -/
def rhoFun (flags : Fin (sortTraceSize d) → Bool) : Fin (arity d) → Fin (arity d) :=
  routeSort d flags (id : Fin (arity d) → Fin (arity d))

def urhoFun (flags : Fin (sortTraceSize d) → Bool) : Fin (arity d) → Fin (arity d) :=
  unrouteSort d flags (id : Fin (arity d) → Fin (arity d))

lemma rho_urho (flags : Fin (sortTraceSize d) → Bool) (i : Fin (arity d)) :
    rhoFun d flags (urhoFun d flags i) = i := by
  have h := congrFun (R.unrouteSort_routeSort d flags (id : Fin (arity d) → Fin (arity d))) i
  rw [R.unrouteSort_apply] at h
  simpa [rhoFun, urhoFun] using h

lemma urho_rho (flags : Fin (sortTraceSize d) → Bool) (i : Fin (arity d)) :
    urhoFun d flags (rhoFun d flags i) = i := by
  have h := congrFun (R.routeSort_unrouteSort d flags (id : Fin (arity d) → Fin (arity d))) i
  rw [R.routeSort_apply] at h
  simpa [rhoFun, urhoFun] using h

/-- the sort permutation for given flags -/
def rhoPerm (flags : Fin (sortTraceSize d) → Bool) : Equiv.Perm (Fin (arity d)) where
  toFun := rhoFun d flags
  invFun := urhoFun d flags
  left_inv := urho_rho R d flags
  right_inv := rho_urho R d flags

/-- The trace of the sort of the flag pattern `p`. -/
def trP (p : Fin (arity d) → Bool) : Fin (sortTraceSize d) → Bool :=
  sortTrace key0 d true p

/-- The sorting permutation of the pattern `p`. -/
def rhoP (p : Fin (arity d) → Bool) : Equiv.Perm (Fin (arity d)) :=
  rhoPerm R d (trP d p)

lemma sort_eq_rho (p : Fin (arity d) → Bool) (i : Fin (arity d)) :
    sort key0 d true p i = p (rhoP R d p i) := by
  have h := congrFun (R.routeSort_sortTrace key0 d true p) i
  rw [R.routeSort_apply] at h
  rw [← h]
  rfl

lemma sort_eq_rho_gen {α : Type} (key : α → ℕ) (f : α → Bool) (hk : key = key0 ∘ f)
    (A : Fin (arity d) → α) (i : Fin (arity d)) :
    sort key d true A i = A (rhoP R d (f ∘ A) i) := by
  have h := congrFun (R.routeSort_sortTrace key d true A) i
  rw [R.routeSort_apply] at h
  rw [← h]
  have htr : sortTrace key d true A = trP d (f ∘ A) := by
    rw [trP, hk, R.sortTrace_of_key_comp]
  rw [htr]
  rfl

lemma sortTrace_gen {α : Type} (key : α → ℕ) (f : α → Bool) (hk : key = key0 ∘ f)
    (A : Fin (arity d) → α) :
    sortTrace key d true A = trP d (f ∘ A) := by
  rw [trP, hk, R.sortTrace_of_key_comp]

/-- first `K` sorted flags are `false` when at least `K` flags are `false`. -/
lemma sorted_first_false (p : Fin (arity d) → Bool) (K : ℕ)
    (hK : K ≤ (Finset.univ.filter fun i => p i = false).card) :
    ∀ i : Fin (arity d), i.1 < K → p (rhoP R d p i) = false := by
  intro i hi
  by_contra hne
  have hq : p (rhoP R d p i) = true := by simpa using hne
  have hmono := R.monotone_sort key0 d p
  have hge : ∀ j : Fin (arity d), i ≤ j → p (rhoP R d p j) = true := by
    intro j hj
    have h1 := hmono hj
    simp only [Function.comp_apply, sort_eq_rho R d p] at h1
    rw [hq] at h1
    cases hpj : p (rhoP R d p j)
    · simp [hpj, key0] at h1
    · rfl
  have hcard1 : (Finset.univ.filter fun j => p (rhoP R d p j) = false).card ≤ i.1 := by
    have : (Finset.univ.filter fun j => p (rhoP R d p j) = false) ⊆ Finset.univ.filter (fun j : Fin (arity d) => j < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      have := hge j (not_lt.mp hji)
      rw [hj] at this
      cases this
    refine le_trans (Finset.card_le_card this) ?_
    have hIio : (Finset.univ.filter (fun j : Fin (arity d) => j < i)) = Finset.Iio i := by
      ext j; simp
    rw [hIio, Fin.card_Iio]
  have hcard2 : (Finset.univ.filter fun j => p (rhoP R d p j) = false).card =
      (Finset.univ.filter fun i => p i = false).card := by
    refine Finset.card_bij (fun j _ => rhoP R d p j) ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro j _ j' _ h; exact (rhoP R d p).injective h
    · intro j hj
      refine ⟨(rhoP R d p).symm j, ?_, by simp⟩
      simpa using hj
  omega

/-- A pattern is determined by its trace and its sorted pattern. -/
lemma pattern_determined (p p' : Fin (arity d) → Bool)
    (htr : trP d p = trP d p')
    (hs : ∀ i, p (rhoP R d p i) = p' (rhoP R d p' i)) : p = p' := by
  have h1 := R.unrouteSort_comp_sort key0 d true (id : Bool → Bool) p
  have h2 := R.unrouteSort_comp_sort key0 d true (id : Bool → Bool) p'
  have hsort : (id : Bool → Bool) ∘ sort key0 d true p = (id : Bool → Bool) ∘ sort key0 d true p' := by
    funext i
    simp only [Function.comp_apply, id_eq, sort_eq_rho R d p, sort_eq_rho R d p', hs i]
  have h2' : unrouteSort d (sortTrace key0 d true p) (id ∘ sort key0 d true p) = id ∘ p' := by
    rw [hsort]
    have : sortTrace key0 d true p = sortTrace key0 d true p' := htr
    rw [this]; exact h2
  have := h1.symm.trans h2'
  simpa using this

end S5B


set_option autoImplicit false

namespace S5C

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives
  Thm410Router Cslib.BitonicSort

/-! Sort block wires: `Nsort d c = (2^d (1+c) + T) + 1`. -/

abbrev Nsort (d c : ℕ) : ℕ := (arity d * (1 + c) + sortTraceSize d) + 1

def regWire (d c : ℕ) (i : Fin (arity d)) (b : Fin (1 + c)) : Fin (Nsort d c) :=
  Fin.castAdd 1 (Fin.castAdd (sortTraceSize d) (finProdFinEquiv (i, b)))

def trWire (d c : ℕ) (j : Fin (sortTraceSize d)) : Fin (Nsort d c) :=
  Fin.castAdd 1 (Fin.natAdd (arity d * (1 + c)) j)

def ancWire (d c : ℕ) : Fin (Nsort d c) :=
  Fin.natAdd (arity d * (1 + c) + sortTraceSize d) (0 : Fin 1)

lemma regWire_val (d c : ℕ) (i : Fin (arity d)) (b : Fin (1 + c)) :
    (regWire d c i b).1 = b.1 + (1 + c) * i.1 := by
  simp [regWire, finProdFinEquiv]

lemma trWire_val (d c : ℕ) (j : Fin (sortTraceSize d)) :
    (trWire d c j).1 = arity d * (1 + c) + j.1 := by
  simp [trWire]

lemma ancWire_val (d c : ℕ) : (ancWire d c).1 = arity d * (1 + c) + sortTraceSize d := by
  simp [ancWire]

lemma wire_cases (d c : ℕ) (u : Fin (Nsort d c)) :
    (∃ i b, u = regWire d c i b) ∨ (∃ j, u = trWire d c j) ∨ u = ancWire d c := by
  refine Fin.addCases (fun v => ?_) (fun v => ?_) u
  · refine Fin.addCases (fun r => ?_) (fun j => ?_) v
    · obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective r
      exact Or.inl ⟨i, b, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · right; right
    have : v = 0 := Subsingleton.elim _ _
    subst this; rfl

lemma packDTA_reg (N w T anc : ℕ) (arr : Fin N → Qubits w) (tr : Qubits T) (i : Fin N) (b : Fin w) :
    packDTA54 N w T anc arr tr
      (Fin.castAdd anc (Fin.castAdd T (finProdFinEquiv (i, b)))) = arr i b := by
  simp [packDTA54, flatReg]

lemma packDTA_tr (N w T anc : ℕ) (arr : Fin N → Qubits w) (tr : Qubits T) (j : Fin T) :
    packDTA54 N w T anc arr tr (Fin.castAdd anc (Fin.natAdd (N * w) j)) = tr j := by
  simp [packDTA54]

lemma packDTA_anc (N w T anc : ℕ) (arr : Fin N → Qubits w) (tr : Qubits T) (j : Fin anc) :
    packDTA54 N w T anc arr tr (Fin.natAdd (N * w + T) j) = false := by
  simp [packDTA54]

/-- the all-`X` layer on a list of wires -/
noncomputable def xLayer {N : ℕ} (L : List (Fin N)) : LayeredCircuit N :=
  LayeredCircuit.seqList (L.map pauliXGate)

lemma xLayer_size {N : ℕ} (L : List (Fin N)) : (xLayer L).size = L.length := by
  unfold xLayer
  rw [LayeredCircuit.seqList_size]
  simp [Function.comp_def]

lemma act_xLayer {N : ℕ} (L : List (Fin N)) (hL : L.Nodup) (y : Qubits N)
    (hy : ∀ u ∈ L, y u = false) :
    act (xLayer L).unitary (ket y) = ket (fun u => if u ∈ L then true else y u) := by
  induction L generalizing y with
  | nil =>
    have h1 : (xLayer ([] : List (Fin N))).unitary = 1 := by
      simp [xLayer, LayeredCircuit.seqList, LayeredCircuit.unitary, LayeredCircuit.toCircuit,
        LayeredCircuit.id, Circuit.unitary]
    rw [h1, act_one]
    simp
  | cons a L ih =>
    have h1 : xLayer (a :: L) = (pauliXGate a).seq (xLayer L) := by
      simp [xLayer, LayeredCircuit.seqList]
    rw [h1, LayeredCircuit.seq_unitary, act_mul, act_pauliXGate_ket]
    rw [List.nodup_cons] at hL
    have hya : y a = false := hy a List.mem_cons_self
    have hy' : ∀ u ∈ L, Function.update y a (!y a) u = false := by
      intro u hu
      have hua : u ≠ a := fun h => hL.1 (h ▸ hu)
      rw [Function.update_of_ne hua]
      exact hy u (List.mem_cons_of_mem a hu)
    rw [ih hL.2 _ hy']
    congr 1
    funext u
    by_cases hua : u = a
    · subst hua; simp [hya]
    · simp [Function.update_of_ne hua, hua]

end S5C


set_option autoImplicit false

namespace S5C

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives
  Thm410Router Cslib.BitonicSort S5B

structure Setup where
  R : BitonicRouting54
  K : ℕ
  c : ℕ
  d : ℕ
  hKd : 2 * K ≤ arity d
  m : ℕ
  partEmb : Fin (2 * K * (c + 1)) ↪ Fin m
  gEmb : Fin (Nsort d c) ↪ Fin m
  hg : ∀ (u : Fin (Nsort d c)) (h : u.1 < 2 * K * (c + 1)), gEmb u = partEmb ⟨u.1, h⟩

namespace Setup

variable (S : Setup)

/-- the blank pad record: MSB set -/
def padRec : Qubits (1 + S.c) := fun b => decide (b.1 = 0)

def rawArr (x : Qubits S.m) : Fin (arity S.d) → Qubits (1 + S.c) :=
  fun i b => x (S.gEmb (regWire S.d S.c i b))

def extArr (x : Qubits S.m) : Fin (arity S.d) → Qubits (1 + S.c) :=
  fun i => if i.1 < 2 * S.K then S.rawArr x i else S.padRec

def msb : Qubits (1 + S.c) → Bool := fun r => r ⟨0, by omega⟩

def patt (x : Qubits S.m) : Fin (arity S.d) → Bool := fun i => S.msb (S.extArr x i)

def keyF : Qubits (1 + S.c) → ℕ := fun r => bitsToNat (recKey54 r)

lemma keyF_eq : S.keyF = key0 ∘ S.msb := by
  funext r
  unfold keyF msb key0 bitsToNat recKey54
  rw [Fin.sum_univ_one]
  simp
  rfl

def measW (j : Fin (2 * S.K)) : Fin S.m :=
  S.partEmb (finProdFinEquiv (j, (⟨0, Nat.succ_pos S.c⟩ : Fin (S.c + 1))))

/-- the support predicate -/
def InS (x : Qubits S.m) : Prop :=
  (∀ u : Fin (Nsort S.d S.c), 2 * S.K * (S.c + 1) ≤ u.1 → x (S.gEmb u) = false) ∧
  S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => x (S.measW j) = false).card

/-- flag pattern from the measured bits `t` -/
def Pt (t : Qubits (2 * S.K)) : Fin (arity S.d) → Bool :=
  fun i => if h : i.1 < 2 * S.K then t ⟨i.1, h⟩ else true

lemma gEmb_reg (i : Fin (arity S.d)) (b : Fin (1 + S.c)) (hi : i.1 < 2 * S.K) :
    S.gEmb (regWire S.d S.c i b) =
      S.partEmb (finProdFinEquiv (⟨i.1, hi⟩, (⟨b.1, by omega⟩ : Fin (S.c + 1)))) := by
  have hv : (regWire S.d S.c i b).1 < 2 * S.K * (S.c + 1) := by
    rw [regWire_val]
    have : i.1 + 1 ≤ 2 * S.K := hi
    have h2 : (1 + S.c) * (i.1 + 1) ≤ (1 + S.c) * (2 * S.K) := Nat.mul_le_mul_left _ this
    nlinarith [b.isLt]
  rw [S.hg _ hv]
  congr 1
  apply Fin.ext
  rw [regWire_val]
  change b.1 + (1 + S.c) * i.1 = b.1 + (S.c + 1) * i.1
  ring

lemma patt_eq (x : Qubits S.m) : S.patt x = S.Pt (fun j => x (S.measW j)) := by
  funext i
  simp only [patt, extArr, Pt]
  by_cases hi : i.1 < 2 * S.K
  · simp only [hi, if_true, dif_pos]
    simp only [rawArr, msb]
    rw [S.gEmb_reg i ⟨0, by omega⟩ hi]
    rfl
  · simp [hi, msb, padRec]

lemma count_Pt (t : Qubits (2 * S.K)) :
    (Finset.univ.filter fun i => S.Pt t i = false).card =
      (Finset.univ.filter fun j : Fin (2 * S.K) => t j = false).card := by
  have hlt : ∀ i : Fin (arity S.d), S.Pt t i = false → i.1 < 2 * S.K := by
    intro i hi
    by_contra h
    simp only [Pt, dif_neg h] at hi
    cases hi
  refine Finset.card_bij (fun i hi => ⟨i.1, hlt i (by simpa using hi)⟩) ?_ ?_ ?_
  · intro i hi
    have hi' : S.Pt t i = false := by simpa using hi
    have h := hlt i hi'
    simp only [Pt, dif_pos h] at hi'
    simpa using hi'
  · intro i _ i' _ h
    exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  · intro j hj
    have hj' : t j = false := by simpa using hj
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 S.hKd⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show (if h : j.1 < 2 * S.K then t ⟨j.1, h⟩ else true) = false
    rw [dif_pos j.2]
    exact hj'

lemma Pt_lt (t : Qubits (2 * S.K)) (i : Fin (arity S.d)) (h : S.Pt t i = false) :
    i.1 < 2 * S.K := by
  by_contra h'
  simp only [Pt, dif_neg h'] at h
  cases h

/-- the sort permutation for the measured pattern `t` -/
def rhoT (t : Qubits (2 * S.K)) : Equiv.Perm (Fin (arity S.d)) := rhoP S.R S.d (S.Pt t)

lemma rhoT_first (t : Qubits (2 * S.K))
    (ht : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => t j = false).card)
    (i : Fin (arity S.d)) (hi : i.1 < S.K) : S.Pt t (S.rhoT t i) = false :=
  sorted_first_false S.R S.d (S.Pt t) S.K (by rw [S.count_Pt]; exact ht) i hi

lemma rhoT_lt (t : Qubits (2 * S.K))
    (ht : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => t j = false).card)
    (i : Fin (arity S.d)) (hi : i.1 < S.K) : (S.rhoT t i).1 < 2 * S.K :=
  S.Pt_lt t _ (S.rhoT_first t ht i hi)

lemma exists_sigma (t : Qubits (2 * S.K))
    (ht : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => t j = false).card) :
    ∃ σ : Equiv.Perm (Fin (2 * S.K)), ∀ (i : Fin (2 * S.K)) (hi : i.1 < S.K),
      (σ i).1 = (S.rhoT t ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩).1 := by
  classical
  let f : Fin (2 * S.K) → Fin (2 * S.K) := fun i =>
    if h : (S.rhoT t ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩).1 < 2 * S.K then
      ⟨(S.rhoT t ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩).1, h⟩ else i
  let s : Finset (Fin (2 * S.K)) := Finset.univ.filter fun i => i.1 < S.K
  have hf : ∀ i : Fin (2 * S.K), i.1 < S.K →
      (f i).1 = (S.rhoT t ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩).1 := by
    intro i hi
    have h := S.rhoT_lt t ht ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩ hi
    simp only [f, dif_pos h]
  have hinj : Set.InjOn f (s : Set (Fin (2 * S.K))) := by
    intro i hi i' hi' h
    have hi1 : i.1 < S.K := by simpa [s] using hi
    have hi2 : i'.1 < S.K := by simpa [s] using hi'
    have h1 := hf i hi1
    have h2 := hf i' hi2
    have : S.rhoT t ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩ = S.rhoT t ⟨i'.1, lt_of_lt_of_le i'.2 S.hKd⟩ := by
      apply Fin.ext
      rw [← h1, ← h2, h]
    have := (S.rhoT t).injective this
    exact Fin.ext (by simpa using congrArg Fin.val this)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (α := Fin (2 * S.K)) (t := (Finset.univ : Finset (Fin (2 * S.K)))) (by simp)
    (s := s) (f := f) (by intro a _; simp) hinj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)), fun i hi => ?_⟩
  have h1 := hg i (by simpa [s] using hi)
  simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
  rw [h1]
  exact hf i hi

noncomputable def sigmaT (t : Qubits (2 * S.K)) : Equiv.Perm (Fin (2 * S.K)) :=
  by classical exact
  if h : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => t j = false).card then
    Classical.choose (S.exists_sigma t h) else 1

lemma sigmaT_spec (t : Qubits (2 * S.K))
    (ht : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => t j = false).card)
    (i : Fin (2 * S.K)) (hi : i.1 < S.K) :
    (S.sigmaT t i).1 = (S.rhoT t ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩).1 := by
  classical
  unfold sigmaT
  rw [dif_pos ht]
  exact Classical.choose_spec (S.exists_sigma t ht) i hi

end Setup

end S5C


set_option autoImplicit false

namespace S5C

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives
  Thm410Router Cslib.BitonicSort S5B

noncomputable def overwrite {m0 m : ℕ} (emb : Fin m0 ↪ Fin m) (z : Qubits m) (y : Qubits m0) :
    Qubits m :=
  fun a => open Classical in if h : ∃ i, emb i = a then y (Classical.choose h) else z a

lemma overwrite_emb {m0 m : ℕ} (emb : Fin m0 ↪ Fin m) (z : Qubits m) (y : Qubits m0) (i : Fin m0) :
    overwrite emb z y (emb i) = y i := by
  classical
  have hex : ∃ j, emb j = emb i := ⟨i, rfl⟩
  unfold overwrite
  rw [dif_pos hex, emb.injective (Classical.choose_spec hex)]

lemma overwrite_off {m0 m : ℕ} (emb : Fin m0 ↪ Fin m) (z : Qubits m) (y : Qubits m0) {a : Fin m}
    (ha : a ∉ Set.range emb) : overwrite emb z y a = z a := by
  classical
  have hnot : ¬ ∃ i, emb i = a := ha
  unfold overwrite
  rw [dif_neg hnot]

lemma regWire_inj (d c : ℕ) {i i' : Fin (arity d)} {b b' : Fin (1 + c)}
    (h : regWire d c i b = regWire d c i' b') : i = i' ∧ b = b' := by
  have h1 : (finProdFinEquiv (i, b) : Fin (arity d * (1 + c))) = finProdFinEquiv (i', b') := by
    apply Fin.ext
    have := congrArg Fin.val h
    simpa [regWire] using this
  have := finProdFinEquiv.injective h1
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

namespace Setup

variable (S : Setup)

noncomputable def Yvec (x : Qubits S.m) : Qubits (Nsort S.d S.c) :=
  packDTA54 (arity S.d) (1 + S.c) (sortTraceSize S.d) 1
    (sort S.keyF S.d true (S.extArr x)) (sortTrace S.keyF S.d true (S.extArr x))

noncomputable def gfun (x : Qubits S.m) : Qubits S.m := overwrite S.gEmb x (S.Yvec x)

def padList : List (Fin (Nsort S.d S.c)) :=
  ((List.finRange (arity S.d)).filter (fun i => decide (2 * S.K ≤ i.1))).map
    (fun i => regWire S.d S.c i ⟨0, by omega⟩)

noncomputable def blockLC : LayeredCircuit (Nsort S.d S.c) :=
  (xLayer S.padList).seq (S.R.bitonicSortKeyCircuit S.d 1 S.c true)

lemma mem_padList (u : Fin (Nsort S.d S.c)) :
    u ∈ S.padList ↔ ∃ i : Fin (arity S.d), 2 * S.K ≤ i.1 ∧ u = regWire S.d S.c i ⟨0, by omega⟩ := by
  simp only [padList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma padList_nodup : S.padList.Nodup := by
  unfold padList
  refine List.Nodup.map ?_ (List.Nodup.filter _ (List.nodup_finRange _))
  intro i i' h
  exact (regWire_inj S.d S.c h).1

lemma padList_length : S.padList.length ≤ arity S.d := by
  unfold padList
  rw [List.length_map]
  refine le_trans (List.length_filter_le _ _) ?_
  simp

lemma blockLC_size : S.blockLC.size ≤ arity S.d + (S.R.bitonicSortKeyCircuit S.d 1 S.c true).size := by
  unfold blockLC
  rw [LayeredCircuit.seq_size, xLayer_size]
  exact Nat.add_le_add_right S.padList_length _

lemma regWire_ge (c : ℕ) (d : ℕ) (i : Fin (arity d)) (b : Fin (1 + c)) (K : ℕ) (hi : 2 * K ≤ i.1) :
    2 * K * (c + 1) ≤ (regWire d c i b).1 := by
  rw [regWire_val]
  have h2 : (1 + c) * (2 * K) ≤ (1 + c) * i.1 := Nat.mul_le_mul_left _ hi
  nlinarith

lemma xblock_input (x : Qubits S.m)
    (hx : ∀ u : Fin (Nsort S.d S.c), 2 * S.K * (S.c + 1) ≤ u.1 → x (S.gEmb u) = false) :
    (fun u => if u ∈ S.padList then true else x (S.gEmb u)) =
      packDTA54 (arity S.d) (1 + S.c) (sortTraceSize S.d) 1 (S.extArr x) (fun _ => false) := by
  funext u
  rcases wire_cases S.d S.c u with ⟨i, b, rfl⟩ | ⟨j, rfl⟩ | rfl
  · have hp : packDTA54 (arity S.d) (1 + S.c) (sortTraceSize S.d) 1 (S.extArr x) (fun _ => false)
        (regWire S.d S.c i b) = S.extArr x i b := packDTA_reg _ _ _ _ _ _ _ _
    rw [hp]
    by_cases hi : i.1 < 2 * S.K
    · have hnot : regWire S.d S.c i b ∉ S.padList := by
        rw [S.mem_padList]
        rintro ⟨i', hi', h'⟩
        have := (regWire_inj S.d S.c h').1
        subst this
        omega
      simp [hnot, extArr, hi, rawArr]
    · have hge : 2 * S.K ≤ i.1 := not_lt.mp hi
      by_cases hb : b.1 = 0
      · have hmem : regWire S.d S.c i b ∈ S.padList := by
          rw [S.mem_padList]
          exact ⟨i, hge, by congr 1; exact Fin.ext hb⟩
        simp [hmem, extArr, hi, padRec, hb]
      · have hnot : regWire S.d S.c i b ∉ S.padList := by
          rw [S.mem_padList]
          rintro ⟨i', hi', h'⟩
          have := (regWire_inj S.d S.c h').2
          exact hb (by simpa using congrArg Fin.val this)
        simp only [hnot, if_false]
        rw [hx _ (regWire_ge S.c S.d i b S.K hge)]
        simp [extArr, hi, padRec, hb]
  · have hnot : trWire S.d S.c j ∉ S.padList := by
      rw [S.mem_padList]
      rintro ⟨i', hi', h'⟩
      have h1 := congrArg Fin.val h'
      rw [trWire_val, regWire_val] at h1
      have := i'.2
      have h3 : (1 + S.c) * (i'.1 + 1) ≤ arity S.d * (1 + S.c) := by
        have := Nat.mul_le_mul_left (1 + S.c) this
        nlinarith
      have h1' : arity S.d * (1 + S.c) + j.1 = 0 + (1 + S.c) * i'.1 := h1
      nlinarith
    have hp : packDTA54 (arity S.d) (1 + S.c) (sortTraceSize S.d) 1 (S.extArr x) (fun _ => false)
        (trWire S.d S.c j) = false := packDTA_tr _ _ _ _ _ _ _
    rw [hp]
    simp only [hnot, if_false]
    apply hx
    rw [trWire_val]
    nlinarith [S.hKd, Nat.zero_le (1 + S.c)]
  · have hnot : ancWire S.d S.c ∉ S.padList := by
      rw [S.mem_padList]
      rintro ⟨i', hi', h'⟩
      have h1 := congrArg Fin.val h'
      rw [ancWire_val, regWire_val] at h1
      have := i'.2
      have h3 : (1 + S.c) * (i'.1 + 1) ≤ arity S.d * (1 + S.c) := by
        have := Nat.mul_le_mul_left (1 + S.c) this
        nlinarith
      have h1' : arity S.d * (1 + S.c) + sortTraceSize S.d = 0 + (1 + S.c) * i'.1 := h1
      nlinarith
    have hp : packDTA54 (arity S.d) (1 + S.c) (sortTraceSize S.d) 1 (S.extArr x) (fun _ => false)
        (ancWire S.d S.c) = false := by
      have := packDTA_anc (arity S.d) (1 + S.c) (sortTraceSize S.d) 1 (S.extArr x)
        (fun _ => false) (0 : Fin 1)
      exact this
    rw [hp]
    simp only [hnot, if_false]
    apply hx
    rw [ancWire_val]
    nlinarith [S.hKd, Nat.zero_le (1 + S.c)]

lemma act_block (x : Qubits S.m)
    (hx : ∀ u : Fin (Nsort S.d S.c), 2 * S.K * (S.c + 1) ≤ u.1 → x (S.gEmb u) = false) :
    act (S.blockLC.mapWires S.gEmb).unitary (ket x) = ket (S.gfun x) := by
  have hy : ∀ u ∈ S.padList, (fun u => x (S.gEmb u)) u = false := by
    intro u hu
    rw [S.mem_padList] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact hx _ (regWire_ge S.c S.d i _ S.K hi)
  have h1 := act_xLayer S.padList S.padList_nodup (fun u => x (S.gEmb u)) hy
  have hact : act S.blockLC.unitary (ket (x ∘ S.gEmb)) = ket (S.Yvec x) := by
    unfold blockLC
    rw [LayeredCircuit.seq_unitary, act_mul]
    change act (S.R.bitonicSortKeyCircuit S.d 1 S.c true).unitary
      (act (xLayer S.padList).unitary (ket (fun u => x (S.gEmb u)))) = _
    rw [h1, S.xblock_input x hx]
    exact S.R.act_bitonicSortKeyCircuit_ket S.d 1 S.c true (S.extArr x)
  refine act_mapWires_ket S.blockLC S.gEmb x (S.Yvec x) hact (S.gfun x) ?_ ?_
  · funext i; exact overwrite_emb S.gEmb x (S.Yvec x) i
  · intro a ha; exact overwrite_off S.gEmb x (S.Yvec x) ha

end Setup

end S5C


set_option autoImplicit false

namespace S5C

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives
  Thm410Router Cslib.BitonicSort S5B

namespace Setup

variable (S : Setup)

/-- output embedding: first `K` registers -/
def outE : Fin (S.K * (S.c + 1)) ↪ Fin S.m where
  toFun p := S.partEmb ⟨p.1, by nlinarith [p.isLt]⟩
  inj' p₁ p₂ h := Fin.ext (by
    have := congrArg Fin.val (S.partEmb.injective h)
    exact this)

/-- measured wires: MSB of each partition register -/
def measE : Fin (2 * S.K) ↪ Fin S.m where
  toFun := S.measW
  inj' j₁ j₂ h := by
    have h1 := finProdFinEquiv.injective (S.partEmb.injective h)
    exact congrArg Prod.fst h1

def tOf (x : Qubits S.m) : Qubits (2 * S.K) := fun j => x (S.measW j)

lemma gEmb_nsort_ge (v : ℕ) (hv : v < 2 * S.K * (S.c + 1)) : v < Nsort S.d S.c := by
  have h1 : 2 * S.K * (S.c + 1) ≤ arity S.d * (1 + S.c) := by
    have := Nat.mul_le_mul_right (1 + S.c) S.hKd
    nlinarith
  simp only [Nsort]
  omega

lemma partEmb_eq_gEmb (v : Fin (2 * S.K * (S.c + 1))) :
    S.partEmb v = S.gEmb ⟨v.1, S.gEmb_nsort_ge v.1 v.2⟩ := by
  rw [S.hg _ v.2]

lemma range_partEmb_sub (a : Fin S.m) (ha : a ∈ Set.range S.partEmb) : a ∈ Set.range S.gEmb := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨_, (S.partEmb_eq_gEmb v).symm⟩

lemma mem_range_outE_iff (u : Fin (Nsort S.d S.c)) :
    S.gEmb u ∈ Set.range S.outE ↔ u.1 < S.K * (S.c + 1) := by
  constructor
  · rintro ⟨v, hv⟩
    have hv2 : v.1 < 2 * S.K * (S.c + 1) := by nlinarith [v.isLt]
    have h1 : S.gEmb u = S.gEmb ⟨v.1, S.gEmb_nsort_ge v.1 hv2⟩ := by
      rw [← hv]
      change S.partEmb ⟨v.1, _⟩ = _
      exact S.partEmb_eq_gEmb ⟨v.1, hv2⟩
    have := S.gEmb.injective h1
    rw [this]
    exact v.2
  · intro hu
    have hu2 : u.1 < 2 * S.K * (S.c + 1) := by nlinarith
    refine ⟨⟨u.1, hu⟩, ?_⟩
    change S.partEmb ⟨u.1, _⟩ = _
    rw [S.hg u hu2]

lemma not_mem_range_outE (a : Fin S.m) (ha : a ∉ Set.range S.gEmb) : a ∉ Set.range S.outE := by
  rintro ⟨v, hv⟩
  apply ha
  have hv2 : v.1 < 2 * S.K * (S.c + 1) := by nlinarith [v.isLt]
  refine ⟨⟨v.1, S.gEmb_nsort_ge v.1 hv2⟩, ?_⟩
  rw [← hv]
  change _ = S.partEmb ⟨v.1, _⟩
  exact (S.partEmb_eq_gEmb ⟨v.1, hv2⟩).symm

lemma regWire_lt_iff (i : Fin (arity S.d)) (b : Fin (1 + S.c)) :
    (regWire S.d S.c i b).1 < S.K * (S.c + 1) ↔ i.1 < S.K := by
  rw [regWire_val]
  constructor
  · intro h
    by_contra hi
    have hi' : S.K ≤ i.1 := not_lt.mp hi
    have : (1 + S.c) * S.K ≤ (1 + S.c) * i.1 := Nat.mul_le_mul_left _ hi'
    nlinarith
  · intro h
    have h1 : i.1 + 1 ≤ S.K := h
    have : (1 + S.c) * (i.1 + 1) ≤ (1 + S.c) * S.K := Nat.mul_le_mul_left _ h1
    nlinarith [b.isLt]


/-- extras (padding records, trace, comparator ancilla) are clean -/
def Clean (x : Qubits S.m) : Prop :=
  ∀ u : Fin (Nsort S.d S.c), 2 * S.K * (S.c + 1) ≤ u.1 → x (S.gEmb u) = false

lemma Yreg (x : Qubits S.m) (i : Fin (arity S.d)) (b : Fin (1 + S.c)) :
    S.gfun x (S.gEmb (regWire S.d S.c i b)) = S.extArr x (S.rhoT (S.tOf x) i) b := by
  unfold gfun
  rw [overwrite_emb]
  unfold Yvec
  have h1 : packDTA54 (arity S.d) (1 + S.c) (sortTraceSize S.d) 1
      (sort S.keyF S.d true (S.extArr x)) (sortTrace S.keyF S.d true (S.extArr x))
      (regWire S.d S.c i b) = sort S.keyF S.d true (S.extArr x) i b :=
    packDTA_reg _ _ _ _ _ _ _ _
  rw [h1]
  have h2 := sort_eq_rho_gen S.R S.d S.keyF S.msb S.keyF_eq (S.extArr x) i
  rw [h2]
  have h3 : S.msb ∘ S.extArr x = S.Pt (S.tOf x) := S.patt_eq x
  rw [h3]
  rfl

lemma Ytr (x : Qubits S.m) (j : Fin (sortTraceSize S.d)) :
    S.gfun x (S.gEmb (trWire S.d S.c j)) = trP S.d (S.Pt (S.tOf x)) j := by
  unfold gfun
  rw [overwrite_emb]
  unfold Yvec
  have h1 : packDTA54 (arity S.d) (1 + S.c) (sortTraceSize S.d) 1
      (sort S.keyF S.d true (S.extArr x)) (sortTrace S.keyF S.d true (S.extArr x))
      (trWire S.d S.c j) = sortTrace S.keyF S.d true (S.extArr x) j :=
    packDTA_tr _ _ _ _ _ _ _
  rw [h1]
  have h2 := sortTrace_gen S.R S.d S.keyF S.msb S.keyF_eq (S.extArr x)
  rw [h2]
  have h3 : S.msb ∘ S.extArr x = S.Pt (S.tOf x) := S.patt_eq x
  rw [h3]

lemma Yanc (x : Qubits S.m) : S.gfun x (S.gEmb (ancWire S.d S.c)) = false := by
  unfold gfun
  rw [overwrite_emb]
  unfold Yvec
  exact packDTA_anc (arity S.d) (1 + S.c) (sortTraceSize S.d) 1 _ _ (0 : Fin 1)

lemma goff (x : Qubits S.m) (a : Fin S.m) (ha : a ∉ Set.range S.gEmb) : S.gfun x a = x a :=
  overwrite_off S.gEmb x _ ha

/-- the common agreement condition -/
def Q (x x' : Qubits S.m) : Prop :=
  (∀ a, a ∉ Set.range S.gEmb → x a = x' a) ∧
  ∀ j : Fin (arity S.d), j.1 < 2 * S.K →
    (∀ i : Fin (arity S.d), i.1 < S.K → S.rhoT (S.tOf x) i ≠ j) →
      S.rawArr x j = S.rawArr x' j

lemma G_agr (x x' : Qubits S.m) (ht : S.tOf x = S.tOf x') :
    S5A.Agr S.outE (S.gfun x) (S.gfun x') ↔ S.Q x x' := by
  have ht' : S.rhoT (S.tOf x') = S.rhoT (S.tOf x) := by rw [ht]
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun j hj hnot => ?_⟩
    · have := h a (fun i hi => S.not_mem_range_outE a ha ⟨i, hi⟩)
      rwa [S.goff x a ha, S.goff x' a ha] at this
    · let i := (S.rhoT (S.tOf x)).symm j
      have hi : ¬ i.1 < S.K := fun hlt => hnot i hlt (by simp [i])
      funext b
      have hb := h (S.gEmb (regWire S.d S.c i b)) (fun i0 hi0 => by
        have : S.gEmb (regWire S.d S.c i b) ∈ Set.range S.outE := ⟨i0, hi0⟩
        rw [S.mem_range_outE_iff, S.regWire_lt_iff] at this
        exact hi this)
      rw [S.Yreg x, S.Yreg x', ht'] at hb
      have hj' : S.rhoT (S.tOf x) i = j := by simp [i]
      rw [hj'] at hb
      simpa [extArr, hj] using hb
  · rintro ⟨h1, h2⟩ a ha
    by_cases hag : a ∈ Set.range S.gEmb
    · obtain ⟨u, rfl⟩ := hag
      rcases wire_cases S.d S.c u with ⟨i, b, rfl⟩ | ⟨j, rfl⟩ | rfl
      · have hi : ¬ i.1 < S.K := by
          intro hlt
          have hm : S.gEmb (regWire S.d S.c i b) ∈ Set.range S.outE :=
            (S.mem_range_outE_iff _).mpr ((S.regWire_lt_iff i b).mpr hlt)
          obtain ⟨i0, hi0⟩ := hm
          exact ha i0 hi0
        rw [S.Yreg x, S.Yreg x', ht']
        by_cases hr : (S.rhoT (S.tOf x) i).1 < 2 * S.K
        · simp only [extArr, hr, if_true]
          have hnot : ∀ i0 : Fin (arity S.d), i0.1 < S.K →
              S.rhoT (S.tOf x) i0 ≠ S.rhoT (S.tOf x) i := by
            intro i0 hi0 h
            have := (S.rhoT (S.tOf x)).injective h
            subst this
            exact hi hi0
          exact congrFun (h2 _ hr hnot) b
        · simp only [extArr, hr, if_false]
      · rw [S.Ytr, S.Ytr, ht]
      · rw [S.Yanc, S.Yanc]
    · rw [S.goff x a hag, S.goff x' a hag]; exact h1 a hag


lemma raw_eq (x : Qubits S.m) (jj : Fin (2 * S.K)) (b : Fin (S.c + 1)) :
    x (S.partEmb (finProdFinEquiv (jj, b))) =
      S.rawArr x ⟨jj.1, lt_of_lt_of_le jj.2 S.hKd⟩ ⟨b.1, by omega⟩ := by
  unfold rawArr
  rw [S.gEmb_reg _ _ jj.2]

lemma partEmb_reg_notin_out (i : Fin (2 * S.K)) (b : Fin (S.c + 1)) (hi : ¬ i.1 < S.K) :
    S.partEmb (finProdFinEquiv (i, b)) ∉ Set.range S.outE := by
  have h1 := S.gEmb_reg ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩ ⟨b.1, by omega⟩ i.2
  have h2 : S.partEmb (finProdFinEquiv (i, b)) =
      S.gEmb (regWire S.d S.c ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩ ⟨b.1, by omega⟩) := h1.symm
  rw [h2, S.mem_range_outE_iff, S.regWire_lt_iff]
  exact hi

lemma sigma_rho_eq {t : Qubits (2 * S.K)}
    (hc : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => t j = false).card)
    (i : Fin (2 * S.K)) (hi : i.1 < S.K) :
    (S.sigmaT t i).1 = (S.rhoT t ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩).1 :=
  S.sigmaT_spec t hc i hi

lemma H_agr (x x' : Qubits S.m) (hx : S.Clean x) (hx' : S.Clean x') (ht : S.tOf x = S.tOf x')
    (hc : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => S.tOf x j = false).card) :
    S5A.Agr S.outE (permPartReg54 S.partEmb (S.sigmaT (S.tOf x)) x)
      (permPartReg54 S.partEmb (S.sigmaT (S.tOf x)) x') ↔ S.Q x x' := by
  set σ := S.sigmaT (S.tOf x) with hσdef
  have hσ : ∀ (i : Fin (2 * S.K)) (hi : i.1 < S.K),
      (σ i).1 = (S.rhoT (S.tOf x) ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩).1 :=
    fun i hi => S.sigma_rho_eq hc i hi
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun j hj hnot => ?_⟩
    · have hpa : a ∉ Set.range S.partEmb := fun hh => ha (S.range_partEmb_sub a hh)
      have := h a (fun i hi => S.not_mem_range_outE a ha ⟨i, hi⟩)
      rwa [permPartReg54_off _ _ _ hpa, permPartReg54_off _ _ _ hpa] at this
    · let jj : Fin (2 * S.K) := ⟨j.1, hj⟩
      let i := σ.symm jj
      have hi : ¬ i.1 < S.K := by
        intro hlt
        have h1 := hσ i hlt
        have h2 : σ i = jj := by simp [i]
        rw [h2] at h1
        apply hnot ⟨i.1, lt_of_lt_of_le i.2 S.hKd⟩ hlt
        apply Fin.ext
        exact h1.symm
      funext b
      have hb := h (S.partEmb (finProdFinEquiv (i, ⟨b.1, by omega⟩)))
        (fun i0 hi0 => S.partEmb_reg_notin_out i _ hi ⟨i0, hi0⟩)
      rw [permPartReg54_part, permPartReg54_part] at hb
      have h2 : σ i = jj := by simp [i]
      rw [h2] at hb
      rw [S.raw_eq x jj ⟨b.1, by omega⟩, S.raw_eq x' jj ⟨b.1, by omega⟩] at hb
      exact hb
  · rintro ⟨h1, h2⟩ a ha
    by_cases hp : a ∈ Set.range S.partEmb
    · obtain ⟨v, rfl⟩ := hp
      obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective v
      have hi : ¬ i.1 < S.K := by
        intro hlt
        have hb : (finProdFinEquiv (i, b)).1 < S.K * (S.c + 1) := by
          have : i.1 + 1 ≤ S.K := hlt
          have h3 : (S.c + 1) * (i.1 + 1) ≤ (S.c + 1) * S.K := Nat.mul_le_mul_left _ this
          change b.1 + (S.c + 1) * i.1 < S.K * (S.c + 1)
          nlinarith [b.isLt]
        exact ha ⟨(finProdFinEquiv (i, b)).1, hb⟩ rfl
      rw [permPartReg54_part, permPartReg54_part, S.raw_eq x (σ i) b, S.raw_eq x' (σ i) b]
      have hj : (σ i).1 < 2 * S.K := (σ i).2
      have hnot : ∀ i0 : Fin (arity S.d), i0.1 < S.K →
          S.rhoT (S.tOf x) i0 ≠ ⟨(σ i).1, lt_of_lt_of_le (σ i).2 S.hKd⟩ := by
        intro i0 hi0 hh
        have h5 := hσ ⟨i0.1, lt_of_lt_of_le hi0 (by omega)⟩ hi0
        have h6 : (σ ⟨i0.1, lt_of_lt_of_le hi0 (by omega)⟩) = σ i := by
          apply Fin.ext
          rw [h5]
          have : (S.rhoT (S.tOf x) ⟨i0.1, _⟩) = S.rhoT (S.tOf x) i0 := rfl
          rw [show (⟨i0.1, lt_of_lt_of_le (lt_of_lt_of_le hi0 (by omega)) S.hKd⟩ : Fin (arity S.d)) = i0 from rfl, hh]
        have h7 := σ.injective h6
        exact hi (by have := congrArg Fin.val h7; simp at this; omega)
      exact congrFun (h2 _ hj hnot) _
    · rw [permPartReg54_off _ _ _ hp, permPartReg54_off _ _ _ hp]
      by_cases hg : a ∈ Set.range S.gEmb
      · obtain ⟨u, rfl⟩ := hg
        have hu : 2 * S.K * (S.c + 1) ≤ u.1 := by
          by_contra hlt
          apply hp
          exact ⟨⟨u.1, not_le.mp hlt⟩, (S.hg u (not_le.mp hlt)).symm⟩
        rw [hx u hu, hx' u hu]
      · exact h1 a hg


lemma Pt_eq_ext (x : Qubits S.m) (j : Fin (arity S.d)) :
    S.Pt (S.tOf x) j = S.extArr x j ⟨0, by omega⟩ := by
  exact (congrFun (S.patt_eq x) j).symm

lemma G_t (x x' : Qubits S.m)
    (hc : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => S.tOf x j = false).card)
    (hc' : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => S.tOf x' j = false).card)
    (h : S5A.Agr S.outE (S.gfun x) (S.gfun x')) : S.tOf x = S.tOf x' := by
  have htr : trP S.d (S.Pt (S.tOf x)) = trP S.d (S.Pt (S.tOf x')) := by
    funext j
    have hn : S.gEmb (trWire S.d S.c j) ∉ Set.range S.outE := by
      intro hm
      rw [S.mem_range_outE_iff, trWire_val] at hm
      have h1 : 2 * S.K * (S.c + 1) ≤ arity S.d * (1 + S.c) := by
        have := Nat.mul_le_mul_right (1 + S.c) S.hKd
        nlinarith
      nlinarith
    have := h _ (fun i hi => hn ⟨i, hi⟩)
    rwa [S.Ytr, S.Ytr] at this
  have hs : ∀ i : Fin (arity S.d), S.Pt (S.tOf x) (rhoP S.R S.d (S.Pt (S.tOf x)) i) =
      S.Pt (S.tOf x') (rhoP S.R S.d (S.Pt (S.tOf x')) i) := by
    intro i
    by_cases hi : i.1 < S.K
    · have h1 := S.rhoT_first (S.tOf x) hc i hi
      have h2 := S.rhoT_first (S.tOf x') hc' i hi
      change S.Pt (S.tOf x) (S.rhoT (S.tOf x) i) = S.Pt (S.tOf x') (S.rhoT (S.tOf x') i)
      rw [h1, h2]
    · have hn : S.gEmb (regWire S.d S.c i ⟨0, by omega⟩) ∉ Set.range S.outE := by
        intro hm
        rw [S.mem_range_outE_iff, S.regWire_lt_iff] at hm
        exact hi hm
      have := h _ (fun i0 hi0 => hn ⟨i0, hi0⟩)
      rw [S.Yreg, S.Yreg] at this
      change S.Pt (S.tOf x) (S.rhoT (S.tOf x) i) = S.Pt (S.tOf x') (S.rhoT (S.tOf x') i)
      rw [S.Pt_eq_ext, S.Pt_eq_ext]
      exact this
  have hp := pattern_determined S.R S.d _ _ htr hs
  funext j
  have := congrFun hp ⟨j.1, lt_of_lt_of_le j.2 S.hKd⟩
  simpa [Pt, j.2] using this

lemma H1 (x : Qubits S.m)
    (hc : S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => S.tOf x j = false).card)
    (v : Fin (S.K * (S.c + 1))) :
    S.gfun x (S.outE v) = permPartReg54 S.partEmb (S.sigmaT (S.tOf x)) x (S.outE v) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := finProdFinEquiv.surjective v
  have hk2 : k.1 < 2 * S.K := by have := k.2; omega
  have hout : S.outE (finProdFinEquiv (k, b)) =
      S.partEmb (finProdFinEquiv (⟨k.1, hk2⟩, b)) := by
    change S.partEmb ⟨(finProdFinEquiv (k, b)).1, _⟩ = _
    congr 1
  rw [hout, permPartReg54_part]
  have h1 := S.gEmb_reg ⟨k.1, lt_of_lt_of_le hk2 S.hKd⟩ ⟨b.1, by omega⟩ hk2
  have h2 : S.partEmb (finProdFinEquiv (⟨k.1, hk2⟩, b)) =
      S.gEmb (regWire S.d S.c ⟨k.1, lt_of_lt_of_le hk2 S.hKd⟩ ⟨b.1, by omega⟩) := h1.symm
  rw [h2, S.Yreg]
  have hr := S.rhoT_lt (S.tOf x) hc ⟨k.1, lt_of_lt_of_le hk2 S.hKd⟩ k.2
  have hσ := S.sigma_rho_eq hc ⟨k.1, hk2⟩ k.2
  have h3 : S.sigmaT (S.tOf x) ⟨k.1, hk2⟩ =
      ⟨(S.rhoT (S.tOf x) ⟨k.1, lt_of_lt_of_le hk2 S.hKd⟩).1, hr⟩ := Fin.ext hσ
  rw [h3, S.raw_eq x ⟨_, hr⟩ b]
  simp only [extArr, hr, if_true]

end Setup

end S5C


set_option autoImplicit false

namespace S5C

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives

/-- the multinomial ket has at least `K` non-blank registers on its support -/
lemma count_of_multinom {n K : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ)
    (hk : K ≤ ∑ i, α i ∧ ∑ i, α i ≤ 2 * K) (s : ℕ) (hs : s = Nat.clog 2 n + 1)
    (y : Qubits (2 * K * s))
    (hy : multinomKet54 n s K α hk y ≠ 0) :
    K ≤ (Finset.univ.filter fun j : Fin (2 * K) =>
      y (finProdFinEquiv (j, (⟨0, by omega⟩ : Fin s))) = false).card := by
  classical
  subst hs
  have hcond : ∀ i : Fin n, (Finset.univ.filter fun r : Fin (2 * K) =>
      splitReg (2 * K) (Nat.clog 2 n + 1) y r = natToBits (Nat.clog 2 n + 1) i.val).card = α i := by
    by_contra hcon
    apply hy
    simp only [multinomKet54, WithLp.ofLp_toLp]
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hcon h1
  let F : Fin n → Finset (Fin (2 * K)) := fun i =>
    Finset.univ.filter fun r : Fin (2 * K) =>
      splitReg (2 * K) (Nat.clog 2 n + 1) y r = natToBits (Nat.clog 2 n + 1) i.val
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ i' ∈ (Finset.univ : Finset (Fin n)),
      i ≠ i' → Disjoint (F i) (F i') := by
    intro i _ i' _ hii'
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
    have h1 : natToBits (Nat.clog 2 n + 1) i.val = natToBits (Nat.clog 2 n + 1) i'.val :=
      hr.symm.trans hr'
    have h2 : particleSym54 n (Nat.clog 2 n + 1) ⟨i.val, by omega⟩ =
        particleSym54 n (Nat.clog 2 n + 1) ⟨i'.val, by omega⟩ := by
      rw [particleSym54_lt (by simp), particleSym54_lt (by simp)]
      exact h1
    have := particleSym54_inj n h2
    exact hii' (Fin.ext (by simpa using congrArg Fin.val this))
  have hsub : (Finset.univ.biUnion F) ⊆ (Finset.univ.filter fun j : Fin (2 * K) =>
      y (finProdFinEquiv (j, (⟨0, by omega⟩ : Fin (Nat.clog 2 n + 1)))) = false) := by
    intro r hr
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_filter] at hr ⊢
    obtain ⟨i, hi⟩ := hr
    have h1 : splitReg (2 * K) (Nat.clog 2 n + 1) y r ⟨0, by omega⟩ = false := by
      rw [hi]
      have := particleSym54_msb n ⟨i.val, by omega⟩
      rw [particleSym54_lt (by simp)] at this
      rw [this]
      simp [Nat.ne_of_lt i.2]
    exact h1
  have hcard : (Finset.univ.biUnion F).card = ∑ i, α i := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ => hcond i
  have := Finset.card_le_card hsub
  omega


lemma bandKet_expand (n q K : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    bandKet n q K w = ∑ α : Fin n → Fin (2 * K + 1),
      (if K ≤ ∑ i, (α i : ℕ) ∧ ∑ i, (α i : ℕ) ≤ 2 * K then
        ((hermCoeff w (fun i => (α i : ℕ)) / Real.sqrt (bandWeight w K) : ℝ) : ℂ) else 0) •
      ket (flatReg n q (fun i => natToBits q (α i))) := by
  classical
  ext z
  simp only [bandKet, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, ket, EuclideanSpace.single_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h1 : z = flatReg n q (fun i => natToBits q (α i)) <;>
    by_cases h2 : K ≤ ∑ i, (α i : ℕ) ∧ ∑ i, (α i : ℕ) ≤ 2 * K <;> simp [h1, h2]

lemma padKet_sum {N e : ℕ} {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (ψ : ι → EuclideanSpace ℂ (Qubits N)) :
    padKet e (∑ i, a i • ψ i) = ∑ i, a i • padKet e (ψ i) := by
  classical
  ext z
  simp only [padKet, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases h : ∀ j : Fin e, z (Fin.natAdd N j) = false <;> simp [h]

lemma support_of_decomp (S : Setup) (n : ℕ) (hn : 1 ≤ n) (hc : S.c = Nat.clog 2 n)
    (V0e : Matrix (Qubits S.m) (Qubits S.m) ℂ) (Pin : EuclideanSpace ℂ (Qubits S.m))
    {ι : Type} [Fintype ι] (a : ι → ℂ) (P : ι → EuclideanSpace ℂ (Qubits S.m))
    (hPin : Pin = ∑ i, a i • P i) (dg : ℕ → Qubits S.m)
    (hP : ∀ i, a i ≠ 0 → ∃ (α : Fin n → ℕ) (hk : S.K ≤ ∑ i, α i ∧ ∑ i, α i ≤ 2 * S.K),
      act V0e (P i) = embedPartAndDeg54 S.partEmb (multinomKet54 n (S.c + 1) S.K α hk) (dg (∑ i, α i)))
    (hdeg : ∀ k (u : Fin (Nsort S.d S.c)), 2 * S.K * (S.c + 1) ≤ u.1 → dg k (S.gEmb u) = false)
    (hext : ∀ u : Fin (Nsort S.d S.c), 2 * S.K * (S.c + 1) ≤ u.1 → S.gEmb u ∉ Set.range S.partEmb)
    (x : Qubits S.m) (hx : (act V0e Pin) x ≠ 0) :
    S.Clean x ∧ S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => S.tOf x j = false).card := by
  classical
  rw [hPin, act_sum] at hx
  simp only [act_smul] at hx
  have hx' : ∑ i, a i * (act V0e (P i)) x ≠ 0 := by
    intro h0; apply hx
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h0
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
  have hai : a i ≠ 0 := left_ne_zero_of_mul hi
  have hpi : (act V0e (P i)) x ≠ 0 := right_ne_zero_of_mul hi
  obtain ⟨α, hk, hα⟩ := hP i hai
  rw [hα] at hpi
  simp only [embedPartAndDeg54_apply] at hpi
  have hcond : ∀ b : Fin S.m, b ∉ Set.range S.partEmb → x b = dg (∑ i, α i) b := by
    by_contra hcon
    apply hpi
    rw [if_neg hcon]
  have hpi2 : multinomKet54 n (S.c + 1) S.K α hk (fun j => x (S.partEmb j)) ≠ 0 := by
    intro h0; apply hpi; rw [if_pos hcond]; exact h0
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [hcond _ (hext u hu), hdeg _ u hu]
  · have := count_of_multinom hn α hk (S.c + 1) (by omega) (fun j => x (S.partEmb j)) hpi2
    exact this

end S5C


set_option autoImplicit false

namespace S5C

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives
  Aux_Thm54 Cslib.BitonicSort

lemma entry_of_act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (x y : ι)
    (h : act M (ket x) = ket y) (z : ι) : M z x = if z = y then 1 else 0 := by
  have h1 := congrFun (congrArg WithLp.ofLp h) z
  have h2 : (act M (ket x)).ofLp z = M z x := by
    simp [act, Matrix.mulVec, dotProduct, ket, PiLp.single_apply]
  rw [h2] at h1
  rw [h1]
  simp [ket, PiLp.single_apply]

lemma exists_gEmb (d c K nq e X : ℕ) (hX : 2 * K * (c + 1) + X = Nsort d c)
    (partEmb : Fin (2 * K * (c + 1)) ↪ Fin (nq + (e + X)))
    (hpe : ∀ v, (partEmb v).1 < nq + e) :
    ∃ gEmb : Fin (Nsort d c) ↪ Fin (nq + (e + X)),
      (∀ (u : Fin (Nsort d c)) (h : u.1 < 2 * K * (c + 1)), gEmb u = partEmb ⟨u.1, h⟩) ∧
      (∀ u : Fin (Nsort d c), 2 * K * (c + 1) ≤ u.1 → nq + e ≤ (gEmb u).1) := by
  classical
  let f : Fin (Nsort d c) → Fin (nq + (e + X)) := fun u =>
    if h : u.1 < 2 * K * (c + 1) then partEmb ⟨u.1, h⟩
    else ⟨nq + e + (u.1 - 2 * K * (c + 1)), by have := u.2; omega⟩
  have hinj : Function.Injective f := by
    intro u u' h
    by_cases h1 : u.1 < 2 * K * (c + 1) <;> by_cases h2 : u'.1 < 2 * K * (c + 1)
    · simp only [f, dif_pos h1, dif_pos h2] at h
      have := partEmb.injective h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [f, dif_pos h1, dif_neg h2] at h
      have := hpe ⟨u.1, h1⟩
      have h3 := congrArg Fin.val h
      simp only at h3
      omega
    · simp only [f, dif_neg h1, dif_pos h2] at h
      have := hpe ⟨u'.1, h2⟩
      have h3 := congrArg Fin.val h
      simp only at h3
      omega
    · simp only [f, dif_neg h1, dif_neg h2] at h
      have h3 := congrArg Fin.val h
      simp only at h3
      exact Fin.ext (by omega)
  refine ⟨⟨f, hinj⟩, fun u h => ?_, fun u hu => ?_⟩
  · change f u = _
    simp only [f, dif_pos h]
  · change nq + e ≤ (f u).1
    have h : ¬ u.1 < 2 * K * (c + 1) := not_lt.mpr hu
    simp only [f, dif_neg h]
    omega


lemma coherent_instance (R : BitonicRouting54) (n K D q e : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hD : 2 * K + 1 ≤ D) (hq : D ≤ 2 ^ q)
    (V0 : Circuit gates12 (n * q + e))
    (partEmb0 : Fin (2 * K * (Nat.clog 2 n + 1)) ↪ Fin (n * q + e))
    (dg0 : ℕ → Qubits (n * q + e))
    (hact0 : ∀ (α : Fin n → ℕ) (hk : K ≤ ∑ i, α i ∧ ∑ i, α i ≤ 2 * K),
      act V0.unitary (padKet e (ket (flatReg n q fun i => natToBits q (α i)))) =
        embedPartAndDeg54 partEmb0 (multinomKet54 n (Nat.clog 2 n + 1) K α hk)
          (dg0 (∑ i, α i))) :
    ∃ (X : ℕ) (V : Circuit gates12 (n * q + (e + X)))
      (out : Fin (K * (Nat.clog 2 n + 1)) ↪ Fin (n * q + (e + X))),
      V.size ≤ V0.size + 2 ^ (Nat.clog 2 (2 * K)) +
        (R.bitonicSortKeyCircuit (Nat.clog 2 (2 * K)) 1 (Nat.clog 2 n) true).size ∧
      ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
        measChannelOut V.unitary (fun _ : Qubits 0 => 1)
          (⟨fun i => i.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin (n * q + (e + X))) out
          (padKet (e + X) (bandKet n q K w)) = dirTensorPow (Nat.clog 2 n + 1) K w := by
  classical
  have hKd : 2 * K ≤ arity (Nat.clog 2 (2 * K)) := by
    simpa using Nat.le_pow_clog (by norm_num : 1 < 2) (2 * K)
  have hle : 2 * K * (Nat.clog 2 n + 1) ≤ Nsort (Nat.clog 2 (2 * K)) (Nat.clog 2 n) := by
    have := Nat.mul_le_mul_right (1 + Nat.clog 2 n) hKd
    simp only [Nsort]
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X, 2 * K * (Nat.clog 2 n + 1) + X =
      Nsort (Nat.clog 2 (2 * K)) (Nat.clog 2 n) := ⟨_, Nat.add_sub_cancel' hle⟩
  let occ := occEmb54 (n * q) e X
  let partEmb : Fin (2 * K * (Nat.clog 2 n + 1)) ↪ Fin (n * q + (e + X)) := partEmb0.trans occ
  have hpe : ∀ v, (partEmb v).1 < n * q + e := fun v => (partEmb0 v).2
  obtain ⟨gEmb, hg, hge⟩ := exists_gEmb (Nat.clog 2 (2 * K)) (Nat.clog 2 n) K (n * q) e X hX
    partEmb hpe
  let S : Setup := ⟨R, K, Nat.clog 2 n, Nat.clog 2 (2 * K), hKd, n * q + (e + X), partEmb, gEmb, hg⟩
  have hext : ∀ u : Fin (Nsort S.d S.c), 2 * S.K * (S.c + 1) ≤ u.1 →
      S.gEmb u ∉ Set.range S.partEmb := by
    rintro u hu ⟨v, hv⟩
    have h1 := hge u hu
    have h2 := hpe v
    have h3 : (gEmb u).1 = (partEmb v).1 := by rw [← hv]
    omega
  let dg : ℕ → Qubits (n * q + (e + X)) := degState54 (n * q) e X dg0
  have hdeg : ∀ k (u : Fin (Nsort S.d S.c)), 2 * S.K * (S.c + 1) ≤ u.1 →
      dg k (S.gEmb u) = false := by
    intro k u hu
    have h1 := hge u hu
    have hnot : ¬ (S.gEmb u).1 < n * q + e := not_lt.mpr h1
    simp only [dg, degState54, dif_neg hnot]
  let V0e : Matrix (Qubits (n * q + (e + X))) (Qubits (n * q + (e + X))) ℂ :=
    embedOp V0.unitary occ
  have hactE : ∀ (α : Fin n → ℕ) (hk : K ≤ ∑ i, α i ∧ ∑ i, α i ≤ 2 * K),
      act V0e (padKet (e + X) (ket (flatReg n q fun i => natToBits q (α i)))) =
        embedPartAndDeg54 partEmb (multinomKet54 n (Nat.clog 2 n + 1) K α hk) (dg (∑ i, α i)) := by
    intro α hk
    change act (embedOp V0.unitary occ) _ = _
    rw [padKet_eq_embedPartAndDeg54_occ, act_embedOp_embedPartAndDeg54, hact0 α hk,
      embedPartAndDeg54_occ_part]
  have hsupp : ∀ (w : EuclideanSpace ℝ (Fin n)) (x : Qubits S.m),
      (act V0e (padKet (e + X) (bandKet n q K w))) x ≠ 0 →
      S.Clean x ∧ S.K ≤ (Finset.univ.filter fun j : Fin (2 * S.K) => S.tOf x j = false).card := by
    intro w x hx
    refine support_of_decomp S n hn rfl V0e (padKet (e + X) (bandKet n q K w))
      (fun α : Fin n → Fin (2 * K + 1) =>
        (if K ≤ ∑ i, (α i : ℕ) ∧ ∑ i, (α i : ℕ) ≤ 2 * K then
          ((hermCoeff w (fun i => (α i : ℕ)) / Real.sqrt (bandWeight w K) : ℝ) : ℂ) else 0))
      (fun α => padKet (e + X) (ket (flatReg n q (fun i => natToBits q (α i))))) ?_ dg ?_ hdeg hext
      x hx
    · rw [bandKet_expand, padKet_sum]
    · intro α hα
      by_cases hc : K ≤ ∑ i, (α i : ℕ) ∧ ∑ i, (α i : ℕ) ≤ 2 * K
      · exact ⟨fun i => (α i : ℕ), hc, hactE _ hc⟩
      · simp [hc] at hα
  let W : Qubits (2 * K) → Matrix (Qubits (n * q + (e + X))) (Qubits (n * q + (e + X))) ℂ :=
    fun t => permMat (permPartReg54 S.partEmb (S.sigmaT t))
  have hSK : S.K = K := rfl
  have hmeas : ∀ j : Fin (2 * K), S.measE j =
      S.partEmb (finProdFinEquiv (j, (⟨0, Nat.succ_pos _⟩ : Fin (Nat.clog 2 n + 1)))) :=
    fun _ => rfl
  have hout : ∀ (k : Fin K) (j : Fin (Nat.clog 2 n + 1)),
      S.outE (finProdFinEquiv (k, j)) =
        S.partEmb (finProdFinEquiv (⟨k.val, by omega⟩, j)) := by
    intro k j
    change S.partEmb ⟨(finProdFinEquiv (k, j)).1, _⟩ = _
    congr 1
  have hW : ∀ t : Qubits (2 * K),
      K ≤ (Finset.univ.filter fun j : Fin (2 * K) => t j = false).card →
      ∃ σ : Equiv.Perm (Fin (2 * K)), (∀ k : Fin K, t (σ ⟨k.val, by omega⟩) = false) ∧
        ∀ x : Qubits (n * q + (e + X)),
          act (W t) (ket x) = ket (permPartReg54 S.partEmb σ x) := by
    intro t ht
    refine ⟨S.sigmaT t, fun k => ?_, fun x => act_permMat_ket _ x⟩
    have h1 := S.sigma_rho_eq ht ⟨k.val, by omega⟩ k.2
    have h2 := S.rhoT_first t ht ⟨k.val, lt_of_lt_of_le (by omega) S.hKd⟩ k.2
    have h3 : S.Pt t (S.rhoT t ⟨k.val, lt_of_lt_of_le (by omega) S.hKd⟩) =
        t (S.sigmaT t ⟨k.val, by omega⟩) := by
      simp only [Setup.Pt]
      rw [dif_pos (by rw [← h1]; exact (S.sigmaT t ⟨k.val, by omega⟩).2)]
      congr 1
      exact Fin.ext h1.symm
    rw [← h3]
    exact h2
  refine ⟨X, embedCircuit54 occ V0 ++ (S.blockLC.mapWires S.gEmb).toCircuit, S.outE, ?_, ?_⟩
  · have h1 : (embedCircuit54 occ V0 ++ (S.blockLC.mapWires S.gEmb).toCircuit).size =
        V0.size + S.blockLC.size := by
      change (embedCircuit54 occ V0 ++ (S.blockLC.mapWires S.gEmb).toCircuit).length = _
      rw [List.length_append]
      have h2 : (embedCircuit54 occ V0).length = V0.size := embedCircuit54_size _ _
      have h3 : (S.blockLC.mapWires S.gEmb).toCircuit.length = S.blockLC.size := by
        have := LayeredCircuit.mapWires_size S.gEmb S.blockLC
        exact this
      rw [h2, h3]
    rw [h1]
    have h4 : S.blockLC.size ≤ 2 ^ S.d + (S.R.bitonicSortKeyCircuit S.d 1 S.c true).size := by
      simpa [arity_eq_two_pow] using S.blockLC_size
    have h6 : S.blockLC.size ≤ 2 ^ Nat.clog 2 (2 * K) +
        (R.bitonicSortKeyCircuit (Nat.clog 2 (2 * K)) 1 (Nat.clog 2 n) true).size := h4
    omega
  · intro w hw
    have hV : (embedCircuit54 occ V0 ++ (S.blockLC.mapWires S.gEmb).toCircuit).unitary =
        (S.blockLC.mapWires S.gEmb).unitary * V0e := by
      rw [circuit_unitary_append, embedCircuit54_unitary]; rfl
    rw [hV]
    have step1 := S5A.coherent_eq_measured V0e (S.blockLC.mapWires S.gEmb).unitary W
      S.measE S.outE ⟨fun i => i.elim0, fun i => i.elim0⟩
      (padKet (e + X) (bandKet n q K w)) S.gfun
      (fun t x => permPartReg54 S.partEmb (S.sigmaT t) x)
      (fun x hx z => entry_of_act_ket _ x _ (S.act_block x (hsupp w x hx).1) z)
      (fun x _ z => by simp [W, permMat])
      (fun x hx => funext fun v => S.H1 x (hsupp w x hx).2 v)
      (fun x x' hx hx' h => S.G_t x x' (hsupp w x hx).2 (hsupp w x' hx').2 h)
      (fun x x' hx hx' ht =>
        (S.G_agr x x' ht).trans ((S.H_agr x x' (hsupp w x hx).1 (hsupp w x' hx').1 ht
          (hsupp w x hx).2).symm))
    rw [step1]
    exact band_channel_algebra_54 n K D q (e + X) hn hK hD hq S.partEmb S.measE S.outE V0e W dg
      hmeas hout hactE hW w hw

end S5C


set_option autoImplicit false

namespace S5F

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives
  Aux_Thm54 Cslib.BitonicSort S5C

lemma extra_cost (R : BitonicRouting54) (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    ((2 : ℝ) ^ (Nat.clog 2 (2 * K)) +
      ((R.bitonicSortKeyCircuit (Nat.clog 2 (2 * K)) 1 (Nat.clog 2 n) true).size : ℝ)) ≤
      (4 + 8 * R.C_sort) * ((n : ℝ) + (K : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ)) *
        ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ 2 := by
  set d := Nat.clog 2 (2 * K) with hd
  set c := Nat.clog 2 n with hc
  set L : ℝ := ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) with hL
  have hCs := R.hC_sort_pos
  have h2d : 2 ^ d ≤ 4 * K := by
    by_cases hd0 : d = 0
    · rw [hd0]; omega
    · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * K) (by omega)
      have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [← hd] at h1
      have : d.pred = d - 1 := rfl
      rw [this] at h1
      omega
  have h2dR : (2 : ℝ) ^ d ≤ 4 * K := by exact_mod_cast h2d
  have hdle : d ≤ Nat.clog 2 ((K + 1) * (n + 1) + 2) :=
    Nat.clog_mono_right 2 (by nlinarith)
  have hd1 : (d : ℝ) + 1 ≤ L := by
    rw [hL]; exact_mod_cast Nat.succ_le_succ hdle
  have hL1 : (1 : ℝ) ≤ L := by rw [hL]; exact_mod_cast Nat.succ_pos _
  have hsz := R.bitonicSortKeyCircuit_size d 1 c true
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set s : ℝ := ((c + 1 : ℕ) : ℝ) with hs
  have hc2 : ((1 : ℕ) : ℝ) + (c : ℝ) + 1 ≤ 2 * s := by
    rw [hs]; push_cast; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
  have hd1sq : ((d : ℝ) + 1) ^ 2 ≤ L ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hd1
  have hs_nn : 0 ≤ s := by linarith
  have hsize : ((R.bitonicSortKeyCircuit d 1 c true).size : ℝ) ≤
      R.C_sort * (4 * K) * L ^ 2 * (2 * s) := by
    refine le_trans hsz ?_
    have h1 : R.C_sort * (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ 2 * (((1 : ℕ) : ℝ) + (c : ℝ) + 1) ≤
        R.C_sort * (4 * K) * L ^ 2 * (2 * s) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left h2dR hCs.le
        · exact hd1sq
        · positivity
        · positivity
      · exact hc2
      · positivity
      · positivity
    simpa [Nat.cast_one] using h1
  have hKsL : (K : ℝ) ≤ (K : ℝ) * s * L ^ 2 := by
    have : (1 : ℝ) ≤ s * L ^ 2 := by
      have : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
      nlinarith
    nlinarith
  have hKs : (K : ℝ) * s * L ^ 2 ≤ ((n : ℝ) + (K : ℝ) * s) * L ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  nlinarith [mul_pos hCs (show (0:ℝ) < K * s * L ^ 2 by positivity)]


lemma n_zero_case (C : ℝ) (hC : 0 < C) (K' K D q : ℕ) :
    ∃ (s e : ℕ) (V : Circuit gates12 (0 * q + e)) (out : Fin (K * s) ↪ Fin (0 * q + e)),
      0 ≤ 2 ^ s ∧
      (V.size : ℝ) ≤
        C * 0 * (Real.log (2 ^ q) + Real.log (0 * D)) +
          C * (0 + K * Real.log (0 + 1)) * Real.log ((K + 1) * (0 + 1)) ^ K' ∧
      ∀ w : EuclideanSpace ℝ (Fin 0), ‖w‖ = 1 →
        measChannelOut V.unitary (fun _ : Qubits 0 => 1)
          (⟨fun i => i.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin (0 * q + e)) out
          (padKet e (bandKet 0 q K w)) = dirTensorPow s K w := by
  let out : Fin (K * 0) ↪ Fin (0 * q + 0) :=
    ⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega)⟩
  refine ⟨0, 0, [], out, by norm_num, ?_, ?_⟩
  · simp [Circuit.size]
  · intro w hw
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, norm_zero] at hw
    norm_num at hw

end S5F

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ K' : ℕ,
      ∀ (n K D q : ℕ), 1 ≤ K → 2 * K + 1 ≤ D → D ≤ 2 ^ q →
        ∃ (s e : ℕ) (V : Circuit gates12 (n * q + e)) (out : Fin (K * s) ↪ Fin (n * q + e)),
          n ≤ 2 ^ s ∧
          (V.size : ℝ) ≤
            C * n * (Real.log (2 ^ q) + Real.log (n * D)) +
              C * (n + K * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K' ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            measChannelOut V.unitary (fun _ : Qubits 0 => 1)
              (⟨fun i => i.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin (n * q + e)) out
              (padKet e (bandKet n q K w)) = dirTensorPow s K w := by
  obtain ⟨R⟩ := bitonic_routing_54
  obtain ⟨C_occ, K_occ, hC_occ, hocc⟩ := occupation_to_nsil_54
  obtain ⟨C_sym, hC_sym, K_sym, hsym⟩ := nsil_symmetrize_54
  obtain ⟨C_V, hCV, K_V, hwit⟩ :=
    Aux_Thm54.exists_witness_54 C_occ hC_occ K_occ hocc C_sym hC_sym K_sym hsym
  have hCs := R.hC_sort_pos
  let C_V' : ℝ := C_V + (4 + 8 * R.C_sort)
  let K_V' : ℕ := max K_V 2
  have hCV' : 0 < C_V' := by dsimp [C_V']; positivity
  obtain ⟨C, hC, hbd⟩ := Aux_Thm54.asymptotic_gate_bound_54 C_V' hCV' K_V'
  refine ⟨C, hC, K_V', fun n K D q hK hD hq => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    simpa using S5F.n_zero_case C hC K_V' K D q
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    obtain ⟨e, V0, partEmb0, dg0, hsize0, hact0⟩ := hwit n K D q hn hK hD hq
    obtain ⟨X, V, out, hVsize, hVeq⟩ :=
      S5C.coherent_instance R n K D q e hn hK hD hq V0 partEmb0 dg0 hact0
    obtain ⟨_, hgate⟩ := hbd n K D q hn hK hD hq
    refine ⟨Nat.clog 2 n + 1, e + X, V, out, ?_, ?_, hVeq⟩
    · exact le_trans (Nat.le_pow_clog (by norm_num) n)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    · have hextra := S5F.extra_cost R n K hn hK
      have hL1 : (1 : ℝ) ≤ ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos _
      have hpow2 : ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ 2 ≤
          ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V' :=
        pow_le_pow_right₀ hL1 (le_max_right _ _)
      have hpowV : ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V ≤
          ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) ^ K_V' :=
        pow_le_pow_right₀ hL1 (le_max_left _ _)
      set s : ℕ := Nat.clog 2 n + 1 with hs
      set L : ℝ := ((Nat.clog 2 ((K + 1) * (n + 1) + 2) + 1 : ℕ) : ℝ) with hL
      have hbase : 0 ≤ (n : ℝ) + (K : ℝ) * (s : ℝ) := by positivity
      have hV : (V.size : ℝ) ≤ (V0.size : ℝ) + (2 : ℝ) ^ (Nat.clog 2 (2 * K)) +
          ((R.bitonicSortKeyCircuit (Nat.clog 2 (2 * K)) 1 (Nat.clog 2 n) true).size : ℝ) := by
        exact_mod_cast hVsize
      have hnn : 0 ≤ (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) := by positivity
      have h1 : C_V * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) ≤
          C_V' * (n : ℝ) * ((q : ℝ) + (Nat.clog 2 (n * D + 2) + 1 : ℕ)) := by
        have : C_V ≤ C_V' := by dsimp [C_V']; linarith
        have := mul_le_mul_of_nonneg_right this hnn
        linarith
      have h2 : C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * L ^ K_V ≤
          C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * L ^ K_V' :=
        mul_le_mul_of_nonneg_left hpowV (by positivity)
      have h3 : (4 + 8 * R.C_sort) * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * L ^ 2 ≤
          (4 + 8 * R.C_sort) * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * L ^ K_V' :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)
      have h4 : C_V' * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * L ^ K_V' =
          C_V * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * L ^ K_V' +
          (4 + 8 * R.C_sort) * ((n : ℝ) + (K : ℝ) * (s : ℝ)) * L ^ K_V' := by
        dsimp [C_V']; ring
      have h5 : 0 ≤ 3 * (K : ℝ) * (s : ℝ) := by positivity
      linarith
