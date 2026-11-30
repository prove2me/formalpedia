-- Prove2me | Definitions.hex_84.hex_1b.Def_CB_19
-- name    : CB_19
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:56:58.535711+00:00
-- url     : https://prove2.me/theorems/841b7548-20b8-5790-bcfa-806e1e26b4d1
-- title:
--   Coordinating Boundaries library, part 19
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.WRAP.Arith` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical
namespace CoordBoundaries.Throughput.WrapImpl
open CongruencyTU
theorem size_mul_pow_le (A D b E : ℕ) (hb : b < 2 ^ E) :
    Nat.size (A * b ^ D) ≤ Nat.size A + D * E := by
  rw [Nat.size_le]
  have h1 : b ^ D ≤ 2 ^ (D * E) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hb.le D
  have h2 : A < 2 ^ Nat.size A := Nat.lt_size_self A
  calc A * b ^ D ≤ A * 2 ^ (D * E) := Nat.mul_le_mul_left _ h1
    _ < 2 ^ Nat.size A * 2 ^ (D * E) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ = _ := by rw [← pow_add]
theorem bitSize_append (u v : List ℤ) : bitSize (u ++ v) = bitSize u + bitSize v := by
  simp [bitSize, List.map_append, List.sum_append]
theorem bitSize_pad (x : List ℤ) (k P : ℕ) :
    bitSize (x ++ [(k : ℤ)] ++ List.replicate P 0) = bitSize x + (1 + Nat.size k) + P := by
  rw [bitSize_append, bitSize_append]
  simp [bitSize, List.map_replicate, List.sum_replicate]
theorem maxAbs_lt (y : List ℤ) (S : ℕ) (h : ∀ z ∈ y, z.natAbs < 2 ^ S) : Wrap.maxAbs y < 2 ^ S := by
  unfold Wrap.maxAbs
  induction y with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_lt (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))
theorem size_le_of_lt {z S : ℕ} (h : z < 2 ^ S) : Nat.size z ≤ S := Nat.size_le.2 h
theorem lt_of_size_le {z S : ℕ} (h : Nat.size z ≤ S) : z < 2 ^ S :=
  lt_of_lt_of_le (Nat.lt_size_self z) (Nat.pow_le_pow_right (by norm_num) h)
theorem succ_le_two_pow (c : ℕ) : c + 1 ≤ 2 ^ c := by
  induction c with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega
theorem cost_ineq (v N K c D A : ℕ) (hv : 2 ≤ v) :
    63 + 7 * N + 1000 * (N + c + 1) + A * (N + 2 + K + v ^ c) ^ D ≤
      v ^ ((c + K + 2) * (D + 1)) * ((A + 2000) * (N + 1) ^ (D + 1)) := by
  have hv1 : 1 ≤ v := by omega
  set e := c + K + 2 with he
  have hvc : 1 ≤ v ^ c := Nat.one_le_pow _ _ (by omega)
  have hK : K + 3 ≤ 2 ^ (K + 2) := by have := succ_le_two_pow (K + 2); omega
  have hvK : 2 ^ (K + 2) ≤ v ^ (K + 2) := Nat.pow_le_pow_left hv _
  have hve : v ^ e = v ^ c * v ^ (K + 2) := by rw [he, show c + K + 2 = c + (K + 2) by ring, pow_add]
  have ha : N + 2 + K + v ^ c ≤ (N + 1) * v ^ e := by
    have : v ^ c + K + 2 ≤ v ^ e := by
      rw [hve]
      have : v ^ c * (K + 3) ≤ v ^ c * v ^ (K + 2) := Nat.mul_le_mul_left _ (le_trans hK hvK)
      nlinarith
    have h1 : 1 ≤ v ^ e := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hb : (N + 2 + K + v ^ c) ^ D ≤ (N + 1) ^ D * v ^ (e * D) := by
    calc (N + 2 + K + v ^ c) ^ D ≤ ((N + 1) * v ^ e) ^ D := Nat.pow_le_pow_left ha D
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hc : 63 + 7 * N + 1000 * (N + c + 1) ≤ 2000 * (N + 1) * v ^ c := by
    have h1 : c + 1 ≤ v ^ c := le_trans (succ_le_two_pow c) (Nat.pow_le_pow_left hv c)
    nlinarith
  have hE1 : v ^ c ≤ v ^ (e * (D + 1)) := Nat.pow_le_pow_right hv1 (by nlinarith)
  have hE2 : v ^ (e * D) ≤ v ^ (e * (D + 1)) := Nat.pow_le_pow_right hv1 (by nlinarith)
  have hN1 : N + 1 ≤ (N + 1) ^ (D + 1) := by
    calc N + 1 = (N + 1) ^ 1 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hN2 : (N + 1) ^ D ≤ (N + 1) ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  set V := v ^ (e * (D + 1))
  set M := (N + 1) ^ (D + 1)
  calc 63 + 7 * N + 1000 * (N + c + 1) + A * (N + 2 + K + v ^ c) ^ D
      ≤ 2000 * (N + 1) * v ^ c + A * ((N + 1) ^ D * v ^ (e * D)) := by
        gcongr
    _ ≤ 2000 * M * V + A * (M * V) := by gcongr
    _ = V * ((A + 2000) * M) := by ring
theorem wc_bound (Nn K c sA DKc S : ℕ) (hS : S ≤ sA + DKc * (Nn + 1)) :
    (Nn + 8) * 2 ^ 55 + ((2 * c + 4) * (Nn + 1) + K + 16) + (Nn + K) + S + 16 ≤
      (2 ^ 59 + 2 * c + 2 * K + 64 + sA + DKc) * (Nn + 1) := by
  have e : (2 ^ 59 + 2 * c + 2 * K + 64 + sA + DKc) * (Nn + 1) =
      2 ^ 59 * (Nn + 1) + 2 * (c * (Nn + 1)) + 2 * (K * (Nn + 1)) + 64 * (Nn + 1) + sA * (Nn + 1) +
        DKc * (Nn + 1) := by ring
  have e2 : (2 * c + 4) * (Nn + 1) = 2 * (c * (Nn + 1)) + 4 * (Nn + 1) := by ring
  have h1 : K ≤ K * (Nn + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : sA ≤ sA * (Nn + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [e, e2]
  omega
theorem small_cost (A D N : ℕ) : A * (N + 1) ^ D + 70 + 7 * N ≤ (A + 2000) * (N + 1) ^ (D + 1) := by
  have h3 : 1 ≤ (N + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have e : (A + 2000) * (N + 1) ^ (D + 1) = A * (N + 1) ^ D * (N + 1) + 2000 * ((N + 1) ^ D * (N + 1)) := by
    rw [pow_succ]; ring
  have h4 : A * (N + 1) ^ D ≤ A * (N + 1) ^ D * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h5 : N + 1 ≤ (N + 1) ^ D * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [e]; omega
end CoordBoundaries.Throughput.WrapImpl
end


