-- Prove2me | solution 1 for OTPPerfectSecrecy.no_information_leakage
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:37:43.888476+00:00
-- url     : https://prove2.me/submissions/16fa2a3d-9ea9-401b-9740-fdb3b37dbd07

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

open OTPPerfectSecrecy

lemma otp_xor_xor {n : Nat} (a b : List.Vector Bool n) :
    List.Vector.map₂ Bool.xor a (List.Vector.map₂ Bool.xor a b) = b := by
  apply List.Vector.ext
  intro i
  rw [List.Vector.get_map₂, List.Vector.get_map₂]
  cases a.get i <;> cases b.get i <;> rfl

lemma otp_encrypt_encrypt {n : Nat} (m : Plaintext n) (c : Ciphertext n) :
    encrypt m (encrypt m c) = c :=
  otp_xor_xor m c

lemma otp_μC_eq_bind {n : Nat} (μM : PMF (Plaintext n)) :
    μC μM = μM.bind (fun m => μC_M m) := by
  simp only [μC, μMK, μC_M, PMF.bind_bind, PMF.bind_map]
  rfl

lemma otp_law_total {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = ∑' m, (μM m : ENNReal) * (μC_M m c : ENNReal) := by
  rw [otp_μC_eq_bind, PMF.bind_apply]

lemma otp_cond_uniform {n : Nat} (m : Plaintext n) (c : Ciphertext n) :
    (μC_M m c : ENNReal) = (Fintype.card (Key n) : ENNReal)⁻¹ := by
  rw [μC_M, PMF.map_apply]
  have h : ∀ k : Key n, (c = encrypt m k) ↔ (k = encrypt m c) := by
    intro k
    constructor
    · rintro rfl; exact (otp_encrypt_encrypt m k).symm
    · rintro rfl; exact (otp_encrypt_encrypt m c).symm
  rw [tsum_eq_single (show Key n from encrypt m c)]
  · rw [if_pos (otp_encrypt_encrypt m c).symm]
    exact PMF.uniformOfFintype_apply _
  · intro k hk
    rw [if_neg (fun hc => hk ((h k).1 hc))]

lemma otp_prob_uniform {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = (Fintype.card (Key n) : ENNReal)⁻¹ := by
  rw [otp_law_total]
  simp_rw [otp_cond_uniform]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma otp_clean {n : Nat} (μM : PMF (Plaintext n))
    (m : Plaintext n) (c : Ciphertext n) :
    (μC_M m c : ENNReal) = (μC μM) c := by
  rw [otp_cond_uniform, otp_prob_uniform]

lemma otp_posterior {n : Nat} (μM : PMF (Plaintext n))
    (m : Plaintext n) (c : Ciphertext n) :
    ((μC_M m c : ENNReal) * (μM m : ENNReal)) / (μC μM) c = (μM m : ENNReal) := by
  rw [otp_clean μM m c, mul_comm]
  apply ENNReal.mul_div_cancel_right
  · rw [otp_prob_uniform]; simp
  · rw [otp_prob_uniform]; simp [Fintype.card_ne_zero]

theorem solution {n : Nat} (μM : PMF (Plaintext n))
    (m : Plaintext n) (c : Ciphertext n)
    (h_pos : (μC μM) c ≠ 0) :
    ((μC_M m c : ENNReal) * (μM m : ENNReal)) / (μC μM) c = (μM m : ENNReal) :=
  otp_posterior μM m c
