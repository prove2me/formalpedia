-- Prove2me | solution 1 for OTPPerfectSecrecy.conditional_ciphertext_uniform
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:37:38.52488+00:00
-- url     : https://prove2.me/submissions/c56048fa-45b1-4923-8025-ec6dd70eff18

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

theorem solution {n : Nat} (m : Plaintext n) (c : Ciphertext n) :
    (μC_M m c : ENNReal) = (Fintype.card (Key n) : ENNReal)⁻¹ :=
  otp_cond_uniform m c
