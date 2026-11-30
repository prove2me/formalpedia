-- Prove2me | Definitions.hex_db.hex_44.Def_CB_78
-- name    : CB_78
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:41:26.557975+00:00
-- url     : https://prove2.me/theorems/db44db53-dbef-582b-afa9-c2212bc679c1
-- title:
--   Coordinating Boundaries library, part 78
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Spec` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_74`, `Definitions.Def_CB_77`, `Definitions.Def_CB_23`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_b1.hex_1f.Def_CB_74
import Definitions.hex_21.hex_7e.Def_CB_77
import Definitions.hex_01.hex_3d.Def_CB_23

section
open Classical
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact Smp
def postL (L : LInst) (K r n N : ℕ) (hist : List ℕ) : LSched :=
  clean L ((List.range r).foldl (fun acc ℓ => better L acc (solveRep L K (colsOf hist n ℓ) N)) [])
theorem ccAlg_eq (q k fuel : ℕ) (L : LInst) (cs : List Bool) :
    ccAlg (q, k, fuel, L, cs) = postL L (kk k fuel) (reps q (kk k fuel) fuel) L.2.length
      (masks (kk k fuel) fuel) (runSeq (wtC (kk k fuel)) (bits (draws (reps q (kk k fuel) fuel) L.2.length fuel) fuel)
        (draws (reps q (kk k fuel) fuel) L.2.length fuel) [] cs) := rfl
theorem len_le_of_feasB (L : LInst) (s : LSched) (h : feasB L s = true) : s.length ≤ L.2.length := by
  simp only [feasB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hall⟩, -⟩ := h
  have hsub : s.map (·.1) ⊆ List.range L.2.length := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact List.mem_range.2 (hall t ht).1.1.1
  have := (List.Nodup.subperm hnd hsub).length_le
  simpa using this
theorem feasB_postL (L : LInst) (K r n N : ℕ) (hist : List ℕ) : feasB L (postL L K r n N hist) = true :=
  feasB_clean _ _
theorem k9 : ∀ k : ℕ, k * 9 ^ k ≤ 2 * 16 ^ k := by
  have h : ∀ k : ℕ, (k + 1) * 9 ^ k ≤ 2 * 16 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : 9 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have e1 : (k + 1 + 1) * 9 ^ (k + 1) = 9 * ((k + 1) * 9 ^ k) + 9 * 9 ^ k := by ring
      rw [e1, pow_succ]
      have := Nat.add_le_add (Nat.mul_le_mul_left 9 ih) (Nat.mul_le_mul_left 9 h1)
      omega
  intro k
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) (h k)
theorem avgC_nonneg (R : ℕ) (f : List Bool → ℝ) (hf : ∀ l, 0 ≤ f l) : 0 ≤ avgC R f := by
  unfold avgC
  exact div_nonneg (Finset.sum_nonneg fun d _ => hf _) (by positivity)
theorem one_sub_pow_le (q k : ℕ) (hq : 1 ≤ q) :
    (1 - 1 / (3 : ℝ) ^ k) ^ (2 * q * 3 ^ k) ≤ 1 / (2 * q) := by
  set y : ℝ := 1 / (3 : ℝ) ^ k with hy
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one h3]; exact one_le_pow₀ (by norm_num)
  have h1 : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
  have h2 : (1 - y) ^ (2 * q * 3 ^ k) ≤ Real.exp (-y) ^ (2 * q * 3 ^ k) :=
    pow_le_pow_left₀ (by linarith) h1 _
  rw [← Real.exp_nat_mul] at h2
  have hyr : ((2 * q * 3 ^ k : ℕ) : ℝ) * (-y) = -(2 * q) := by
    rw [hy]; push_cast; field_simp
  rw [hyr] at h2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (0 : ℝ) < 2 * q := by linarith
  have h4 : Real.exp (-(2 * q : ℝ)) ≤ 1 / (2 * q) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le hq'
    have := Real.add_one_le_exp (2 * q : ℝ); linarith
  linarith
theorem fuel_facts (q n k e fuel : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k) (he : e = 8 + 3 * q)
    (hf : (n + 2) ^ e * 16 ^ k ≤ fuel) :
    2 ^ k ≤ fuel ∧ 2 * q * 3 ^ k * n ≤ fuel ∧
      2 * q * (2 * q * 3 ^ k * n) * k * n * (2 * q * 3 ^ k * n + 1) ≤ fuel := by
  have hq3 : 32 * q ^ 3 * n ^ 3 ≤ (n + 2) ^ e := by
    rw [he]
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : q ^ 3 ≤ (n + 2) ^ (3 * q) := by
      rw [pow_mul]
      calc q ^ 3 ≤ (2 ^ q) ^ 3 := Nat.pow_le_pow_left h1.le 3
        _ = (2 ^ 3) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((n + 2) ^ 3) ^ q := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 3) q
    have h3 : 32 ≤ (n + 2) ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ n + 2 by omega) 5)
    have h4 : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc 32 * q ^ 3 * n ^ 3 = 32 * (q ^ 3 * n ^ 3) := by ring
      _ ≤ (n + 2) ^ 5 * ((n + 2) ^ (3 * q) * (n + 2) ^ 3) :=
          Nat.mul_le_mul h3 (Nat.mul_le_mul h2 h4)
      _ = (n + 2) ^ (8 + 3 * q) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hk9 := k9 k
  set T := 2 * q * 3 ^ k * n with hT
  have hT1 : 1 ≤ T := by
    have : 0 < 2 * q * 3 ^ k * n := Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by omega)
    omega
  have hX : 2 * q * T * k * n * (T + 1) ≤ 32 * q ^ 3 * n ^ 3 * 16 ^ k := by
    have h9 : (3 ^ k) * (3 ^ k) = 9 ^ k := by rw [← mul_pow]; norm_num
    have hb : 2 * q * T * k * n * (T + 1) ≤ 2 * q * T * k * n * (2 * T) :=
      Nat.mul_le_mul_left _ (by omega)
    have heq : 2 * q * T * k * n * (2 * T) = 16 * q ^ 3 * n ^ 3 * (k * 9 ^ k) := by
      rw [hT, ← h9]; ring
    calc _ ≤ 2 * q * T * k * n * (2 * T) := hb
      _ = 16 * q ^ 3 * n ^ 3 * (k * 9 ^ k) := heq
      _ ≤ 16 * q ^ 3 * n ^ 3 * (2 * 16 ^ k) := Nat.mul_le_mul_left _ hk9
      _ = 32 * q ^ 3 * n ^ 3 * 16 ^ k := by ring
  have hmain : 32 * q ^ 3 * n ^ 3 * 16 ^ k ≤ fuel :=
    le_trans (Nat.mul_le_mul_right _ hq3) hf
  refine ⟨?_, ?_, le_trans hX hmain⟩
  · have : 2 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have : 1 ≤ (n + 2) ^ e := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · have : T ≤ 2 * q * T * k * n * (T + 1) := by
      have : 1 ≤ 2 * q * k * n * (T + 1) := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 2 * q by omega) hk) hn)
          (show 1 ≤ T + 1 by omega)
        simpa using this
      nlinarith
    omega
end CoordBoundaries.Throughput.CC
end


