-- Prove2me | solution 2 for LovaszTriangleFree.cubic_moment_hoffman_vertex_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:46:39.519982+00:00
-- url     : https://prove2.me/submissions/1a8fcc2c-e4b0-49ee-a489-e406d1515e7b

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
import Theorems.hex_50.hex_3b.Thm_LovaszTriangleFree_cauchy_star_degree_barrier_ge_five

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (n d m : Nat)
    (hm : 0 < m)
    (hd : 0 < d)
    (hn : d ≤ n)
    (hcauchy : d ≤ m * m)
    (hcubic : d * d < m * (n - d)) :
    (m + d) * (d * d) < m * m * m * n ∧ (2 * m < d → 16 ≤ n) := by
  have hmd : d * d + m * d < m * n := by
    rw [Nat.mul_sub] at hcubic
    have hle : m * d ≤ m * n := Nat.mul_le_mul_left m hn
    omega
  have hstep1 : (m + d) * d < m * n := by
    have : (m + d) * d = m * d + d * d := Nat.add_mul m d d
    omega
  have hstep2 : (m + d) * (d * d) ≤ (m + d) * d * (m * m) := by
    have : (m + d) * (d * d) = (m + d) * d * d := by rw [Nat.mul_assoc]
    rw [this]
    exact Nat.mul_le_mul_left ((m + d) * d) hcauchy
  have hstep3 : (m + d) * d * (m * m) < m * n * (m * m) :=
    Nat.mul_lt_mul_of_pos_right hstep1 (Nat.mul_pos hm hm)
  have hstep4 : m * n * (m * m) = m * m * m * n := by grind
  refine ⟨by omega, ?_⟩
  intro hgt3
  have hd5 : 5 ≤ d := cauchy_star_degree_barrier_ge_five d m hcauchy hgt3
  have h3m : 3 * m * d < (m + d) * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
  have h3md : m * (3 * d) < m * n := by
    have : m * (3 * d) = 3 * m * d := by grind
    omega
  have h3d : 3 * d < n := Nat.lt_of_mul_lt_mul_left h3md
  omega
