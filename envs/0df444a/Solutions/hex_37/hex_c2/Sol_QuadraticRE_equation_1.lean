-- Prove2me | solution 1 for QuadraticRE.equation_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:40:16.355189+00:00
-- url     : https://prove2.me/submissions/da90af61-7af2-4a10-8372-49b021757600

import Mathlib
import Definitions.hex_4f.hex_22.Def_QuadraticRE_encE

namespace QuadraticRE

theorem eq1_sum_blocks (f : ℕ → F2) (N : ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k * N), f i
      = ∑ ν ∈ Finset.range k, ∑ i ∈ Finset.range N, f (ν * N + i)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, eq1_sum_blocks f N k, Finset.sum_range_succ]

theorem eq1_base (v w t t₁ t₂ : F2) :
    ∑ ν : Fin 4, shA v t ν * shC w t₁ t₂ ν = v * w := by
  have h2 : (2 : F2) = 0 := rfl
  simp only [Fin.sum_univ_four, shA, shC]
  simp
  linear_combination (t * w + t₁ * v + t₁ * t + t * t₂) * h2

theorem eq1_gen (θ θ' : ℕ → F2) :
    ∀ (j n n' : ℕ) (v w : F2),
      ∑ i ∈ Finset.range (4 ^ j), leafShare .A θ j n v i * leafShare .C θ' j n' w i = v * w
  | 0, n, n', v, w => by simp [leafShare]
  | j + 1, n, n', v, w => by
    rw [pow_succ, mul_comm, eq1_sum_blocks]
    have key : ∀ ν ∈ Finset.range 4,
        ∑ i ∈ Finset.range (4 ^ j),
          leafShare .A θ (j + 1) n v (ν * 4 ^ j + i) * leafShare .C θ' (j + 1) n' w (ν * 4 ^ j + i)
        = oneLevel .A θ n v (Fin.ofNat 4 ν) * oneLevel .C θ' n' w (Fin.ofNat 4 ν) := by
      intro ν _
      have hp : 0 < 4 ^ j := by positivity
      rw [← eq1_gen θ θ' j (4 * n + 1 + (Fin.ofNat 4 ν : Fin 4)) (4 * n' + 1 + (Fin.ofNat 4 ν : Fin 4))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hd : (ν * 4 ^ j + i) / 4 ^ j = ν := by
        rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, zero_add]
      have hm : (ν * 4 ^ j + i) % 4 ^ j = i := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      simp only [leafShare, hd, hm]
    rw [Finset.sum_congr rfl key, ← Fin.sum_univ_eq_sum_range
      (fun ν => oneLevel .A θ n v (Fin.ofNat 4 ν) * oneLevel .C θ' n' w (Fin.ofNat 4 ν))]
    have hc : ∀ x : Fin 4, (Fin.ofNat 4 (x : ℕ) : Fin 4) = x := by decide
    simp only [hc, oneLevel]
    exact eq1_base _ _ _ _ _

theorem eq1_part1 (j : ℕ) (a c : F2) (θA : Fin (maskLen .A j) → F2)
    (θC : Fin (maskLen .C j) → F2) :
    ∑ i, Sh .A j a θA i * Sh .C j c θC i = a * c := by
  rw [← eq1_gen (rd θA) (rd θC) j 0 0 a c]
  exact Fin.sum_univ_eq_sum_range
    (fun i => leafShare .A (rd θA) j 0 a i * leafShare .C (rd θC) j 0 c i) (4 ^ j)

theorem eq1_dShare (j h : ℕ) (d : F2) (R : Tape j h) : ∑ i, dShare d R i = d := by
  have hp : 0 < 4 ^ j := by positivity
  set g : ℕ → F2 := fun k =>
    if hk : k < 4 ^ j - 1 then dbar R ⟨k, hk⟩ else d + ∑ t, dbar R t with hg
  have h1 : ∑ i : Fin (4 ^ j), dShare d R i = ∑ k ∈ Finset.range (4 ^ j), g k := by
    rw [← Fin.sum_univ_eq_sum_range g]
    rfl
  have h2 : ∑ k ∈ Finset.range (4 ^ j - 1), g k = ∑ t, dbar R t := by
    rw [← Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_congr rfl
    intro t _
    simp [hg, t.isLt]
  have h3 : 4 ^ j = (4 ^ j - 1) + 1 := by omega
  rw [h1, h3, Finset.sum_range_succ, h2]
  have h4 : g (4 ^ j - 1) = d + ∑ t, dbar R t := by simp [hg]
  rw [h4]
  have h2' : (2 : F2) = 0 := rfl
  linear_combination (∑ t, dbar R t) * h2'

end QuadraticRE

open QuadraticRE in
theorem solution (j : ℕ) :
    (∀ (a c : F2) (θA : Fin (maskLen .A j) → F2) (θC : Fin (maskLen .C j) → F2),
      ∑ i, Sh .A j a θA i * Sh .C j c θC i = a * c) ∧
    (∀ (h : ℕ) (a b c d : F2) (R : Tape j h), ∑ i, leafY a b c d R i = a * b * c + d) := by
  refine ⟨eq1_part1 j, ?_⟩
  intro h a b c d R
  have e1 := eq1_part1 j a c (thetaA R) (thetaC R)
  have e2 := eq1_dShare j h d R
  simp only [leafY, Finset.sum_add_distrib, e2]
  have : ∑ i, leafA a R i * b * leafC c R i = b * ∑ i, leafA a R i * leafC c R i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [this]
  simp only [leafA, leafC, e1]
  ring
