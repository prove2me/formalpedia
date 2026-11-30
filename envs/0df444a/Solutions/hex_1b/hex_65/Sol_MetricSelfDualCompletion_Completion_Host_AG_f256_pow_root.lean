-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.f256_pow_root
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:42:21.010352+00:00
-- url     : https://prove2.me/submissions/33a323b9-63dc-40fc-acc4-37936e23738c

import Mathlib
import Definitions.hex_80.hex_10.Def_QEC_Coding_FiniteFieldMultiplication_Field
open QEC.Coding
namespace F256PowRoot
theorem card_F256 : Fintype.card F256 = 256 := by
  have hf : QEC.Coding.f256Modulus ≠ 0 := QEC.Coding.f256Modulus_monic.ne_zero
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F256)
  have h2 : Module.finrank (ZMod 2) F256 = 8 := by
    rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, QEC.Coding.f256Modulus_natDegree]
  rw [h1, h2, ZMod.card]; norm_num
theorem pow256 (x : F256) : x ^ 256 = x := by
  have := FiniteField.pow_card x; rwa [card_F256] at this
theorem pow_256_pow (x : F256) (m : ℕ) : x ^ (256 ^ m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, pow256]
theorem key (y : F256) (κ : ℕ) : y ^ (16 ^ (κ % 2) * 16 ^ κ) = y := by
  have : 16 ^ (κ % 2) * 16 ^ κ = 256 ^ ((κ + 1) / 2) * (16 ^ ((κ % 2) + κ - 2 * ((κ + 1) / 2))) := by
    rw [show (256 : ℕ) = 16 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have h2 : (κ % 2) + κ - 2 * ((κ + 1) / 2) = 0 := by omega
  rw [this, h2, pow_zero, mul_one, pow_256_pow]
end F256PowRoot
theorem solution (κ : ℕ) (y : F256) :
    (y ^ (16 ^ (κ % 2))) ^ (16 ^ κ) = y ∧ (y ^ (16 ^ κ)) ^ (16 ^ (κ % 2)) = y := by
  constructor
  · rw [← pow_mul]; exact F256PowRoot.key y κ
  · rw [← pow_mul, mul_comm]; exact F256PowRoot.key y κ
