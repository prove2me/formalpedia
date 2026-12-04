-- Prove2me | Definitions.hex_45.hex_2e.Def_OTPPerfectSecrecyBasic
-- name    : OTPPerfectSecrecyBasic
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T19:29:30.601962+00:00
-- url     : https://prove2.me/theorems/452e5669-e567-57c6-92a7-ce60a6d098b1
-- title:
--   Boolean-vector one-time-pad primitives
-- statement:
--   Defines length-n Boolean-vector plaintexts, keys, and ciphertexts; coordinatewise Boolean XOR; one-time-pad encryption; and the finite and nonempty instances for the key and ciphertext types.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/Basic.lean

import Mathlib

namespace OTPPerfectSecrecy

def Plaintext (n : Nat) := List.Vector Bool n
def Key (n : Nat) := List.Vector Bool n
def Ciphertext (n : Nat) := List.Vector Bool n

def vec_xor {n : Nat} (v₁ : Plaintext n) (v₂ : Key n) : Ciphertext n :=
  List.Vector.map₂ Bool.xor v₁ v₂

def encrypt {n : Nat} (m : Plaintext n) (k : Key n) : Ciphertext n :=
  vec_xor m k

instance key_fintype {n : Nat} : Fintype (Key n) := by
  unfold Key
  infer_instance

instance key_nonempty {n : Nat} : Nonempty (Key n) := by
  unfold Key
  infer_instance

instance ciphertext_fintype {n : Nat} : Fintype (Ciphertext n) := by
  unfold Ciphertext
  infer_instance

instance ciphertext_nonempty {n : Nat} : Nonempty (Ciphertext n) := by
  unfold Ciphertext
  infer_instance

end OTPPerfectSecrecy


