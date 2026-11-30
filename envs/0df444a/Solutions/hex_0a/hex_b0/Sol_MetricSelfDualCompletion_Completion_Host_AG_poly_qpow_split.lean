-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.poly_qpow_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:25:41.516553+00:00
-- url     : https://prove2.me/submissions/dfd080e3-f0c4-4e13-b96f-e533982159d3

import Mathlib
import Definitions.hex_80.hex_10.Def_QEC_Coding_FiniteFieldMultiplication_Field
open QEC.Coding Polynomial Finset
namespace PolyQpowSplit
instance charP2 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
theorem card_F256 : Fintype.card F256 = 256 := by
  have hf : QEC.Coding.f256Modulus ≠ 0 := QEC.Coding.f256Modulus_monic.ne_zero
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F256)
  have h2 : Module.finrank (ZMod 2) F256 = 8 := by
    rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, QEC.Coding.f256Modulus_natDegree]
  rw [h1, h2, ZMod.card]; norm_num
theorem pow_256_pow (x : F256) (m : ℕ) : x ^ (256 ^ m) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih]
    have := FiniteField.pow_card x; rwa [card_F256] at this
theorem root_pow (κ : ℕ) (y : F256) : (y ^ (16 ^ (κ % 2))) ^ (16 ^ κ) = y := by
  rw [← pow_mul]
  have : 16 ^ (κ % 2) * 16 ^ κ = 256 ^ ((κ + 1) / 2) := by
    rw [show (256 : ℕ) = 16 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  rw [this, pow_256_pow]
theorem q_eq (κ : ℕ) : (16 : ℕ) ^ κ = 2 ^ (4 * κ) := by rw [pow_mul]; norm_num
theorem sum_pow_q (κ : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial F256) :
    (∑ m ∈ s, f m) ^ (16 ^ κ) = ∑ m ∈ s, f m ^ (16 ^ κ) := by
  have : CharP (Polynomial F256) 2 := Polynomial.charP
  rw [q_eq]; exact sum_pow_char_pow (p := 2) (n := 4 * κ) s f
theorem sum_range_mul (N Q : ℕ) (f : ℕ → Polynomial F256) :
    ∑ n ∈ range (N * Q), f n = ∑ m ∈ range N, ∑ j ∈ range Q, f (m * Q + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
end PolyQpowSplit
open PolyQpowSplit in
theorem solution (κ N : ℕ) (p : Polynomial F256) (hp : p.natDegree < N * 16 ^ κ) :
    ∃ δ : ℕ → Polynomial F256, (∀ j, (δ j).natDegree < N) ∧
      p = ∑ j ∈ Finset.range (16 ^ κ), X ^ j * δ j ^ (16 ^ κ) := by
  set Q := 16 ^ κ with hQ
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hp
    · exact h
  refine ⟨fun j => ∑ m ∈ range N, C ((p.coeff (m * Q + j)) ^ (16 ^ (κ % 2))) * X ^ m, ?_, ?_⟩
  · intro j
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := N - 1) ?_) (by omega)
    intro m hm
    rw [mem_range] at hm
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · have hp' : p = ∑ n ∈ range (N * Q), C (p.coeff n) * X ^ n :=
      p.as_sum_range_C_mul_X_pow' hp
    conv_lhs => rw [hp', sum_range_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_pow_q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← C_pow, root_pow, ← pow_mul, pow_add]
    ring
