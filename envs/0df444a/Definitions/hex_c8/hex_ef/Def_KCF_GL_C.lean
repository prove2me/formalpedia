-- Prove2me | Definitions.hex_c8.hex_ef.Def_KCF_GL_C
-- name    : KCF_GL_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:47.196727+00:00
-- url     : https://prove2.me/theorems/c8ef2cf7-56a2-4bfa-81b4-3b2a3f222b7c
-- title:
--   k-coloring reduces to k-list-coloring
-- statement:
--   For every $k$, every running-time bound $T\ge 1$ and all error bounds $\eta_Y,\eta_N$: if $k$-list-coloring is decided by a randomized algorithm in time $O^*(T(n))$ with errors $\eta_Y,\eta_N$, then so is $k$-coloring of graphs.
--
--   The algorithm writes the list instance with all lists $\{0,\dots,k-1\}$ and runs the given list-coloring algorithm on it through the interpreter.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_a7.hex_15.Def_KCF_GL_B

open Classical

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem bitSize_le_of_forall (l : List ℤ) (B : ℕ) (h : ∀ z ∈ l, z.natAbs ≤ B) :
    bitSize l ≤ l.length * (1 + B) := by
  unfold bitSize
  have : ∀ y ∈ l.map (fun z => 1 + Nat.size z.natAbs), y ≤ 1 + B := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have h1 := h z hz
    have h2 : Nat.size z.natAbs ≤ z.natAbs := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have := List.sum_le_card_nsmul _ _ this
  simpa [mul_comm] using this

theorem mem_encList_listify (k : ℕ) (g : GraphInstance) (z : ℤ) (hz : z ∈ encList (listify k g)) :
    z.natAbs ≤ g.n + k + 1 := by
  rw [encList_listify] at hz
  rcases List.mem_append.mp hz with h | h
  · simp only [encGraph, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Int.natAbs_natCast]; omega
    · simp only [adjBits, List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, _, _, _, rfl⟩ := h
      split_ifs <;> simp <;> omega
  · simp only [List.mem_flatMap, encFinset, listify, List.mem_cons, List.mem_map, Finset.mem_sort,
      Finset.mem_range] at h
    obtain ⟨_, _, h⟩ := h
    rcases h with rfl | ⟨i, hi, rfl⟩
    · simp only [Finset.card_range, Int.natAbs_natCast]; omega
    · have : ∃ j < k, i = (j : ℤ) := by simpa [Finset.sort_range] using hi
      obtain ⟨j, hj, rfl⟩ := this
      simp only [Int.natAbs_natCast]; omega

noncomputable def rk (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (200 * (k + 2) * (k + 2) + 20 * GC2 k + 2000) * (Polynomial.X + 1) ^ 2

theorem rk_eval (k s : ℕ) : (rk k).eval s = (200 * (k + 2) * (k + 2) + 20 * GC2 k + 2000) * (s + 1) ^ 2 := by
  simp [rk]

theorem forCost_le (N S Tb : ℕ) : forCost N S Tb ≤ 7 + S + N * (Tb + S + 10) := by
  unfold forCost; nlinarith

theorem arith_bounds (s L n k G : ℕ) (hL : L ≤ s) (hn : n ≤ L) :
    (L + n * (k + 1)) * (1 + (n + k + 1)) ≤ (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ^ 2 ∧
    17 * L + 80 + (L + n * (k + 1)) + k + 10 ≤ (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ^ 2 ∧
    20 + (7 + 1 + L * (10 + 1 + 10)) + (7 + 1 + n * (G + 1 + 10)) ≤
      (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ^ 2 := by
  have h1 : n * (k + 1) ≤ s * (k + 1) := Nat.mul_le_mul_right _ (by omega)
  have hA : L + n * (k + 1) ≤ (s + 1) * (k + 2) := by nlinarith
  have hB : 1 + (n + k + 1) ≤ (s + 1) * (k + 2) := by nlinarith
  have hs : 1 ≤ (s + 1) := by omega
  have hsq : (s + 1) ≤ (s + 1) ^ 2 := by nlinarith
  have hC : ((s + 1) * (k + 2)) * ((s + 1) * (k + 2)) ≤
      (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ^ 2 := by
    have : ((s + 1) * (k + 2)) * ((s + 1) * (k + 2)) = ((k + 2) * (k + 2)) * (s + 1) ^ 2 := by ring
    rw [this]; apply Nat.mul_le_mul_right; nlinarith
  refine ⟨le_trans (Nat.mul_le_mul hA hB) hC, ?_, ?_⟩
  · have : 17 * L + 80 + (L + n * (k + 1)) + k + 10 ≤ 200 * ((s + 1) * (k + 2)) := by nlinarith
    have h2 : 200 * ((s + 1) * (k + 2)) ≤ (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) := by
      nlinarith
    have h3 : (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ≤
        (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
    omega
  · have h2 : 20 + (7 + 1 + L * (10 + 1 + 10)) + (7 + 1 + n * (G + 1 + 10)) ≤
        (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) := by nlinarith
    have h3 : (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ≤
        (200 * (k + 2) * (k + 2) + 20 * G + 2000) * (s + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
    omega

theorem graph_bounds (k : ℕ) (g : GraphInstance) :
    bitSize (encList (listify k g)) ≤ (rk k).eval (bitSize (encGraph g)) ∧
    gB g + gO k g g.n + k + 10 ≤ (rk k).eval (bitSize (encGraph g)) ∧
    GTB k g ≤ (rk k).eval (bitSize (encGraph g)) := by
  have hL : gL g ≤ bitSize (encGraph g) := by rw [← length_encGraph]; exact length_le_bitSize _
  have hn := n_le_gL g
  rw [rk_eval]
  have hy := bitSize_le_of_forall _ (g.n + k + 1) (mem_encList_listify k g)
  rw [gy_length] at hy
  have hOn : gO k g g.n = gL g + g.n * (k + 1) := rfl
  have hBe := gB_eq g
  obtain ⟨a1, a2, a3⟩ := arith_bounds (bitSize (encGraph g)) (gL g) g.n k (GC2 k) hL hn
  have f1 := forCost_le (gL g) 1 10
  have f2 := forCost_le g.n 1 (GC2 k)
  refine ⟨le_trans hy a1, by rw [hOn, hBe]; exact a2, ?_⟩
  unfold GTB; omega

theorem graph_of_list_aux (k : ℕ) (T : ℕ → ℝ) (ηY ηN : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n)
    (h : RandDecides encList ListInstance.n (MaxListLE k) ListColorable (fun I => T I.n) ηY ηN) :
    RandDecides encGraph GraphInstance.n (fun _ => True) (GraphInstance.KColorable k)
      (fun g => T g.n) ηY ηN := by
  refine randDecides_of_build encGraph GraphInstance.n (fun _ => True) (GraphInstance.KColorable k)
    (fun g => T g.n) encList ListInstance.n (MaxListLE k) ListColorable (fun I => T I.n) ηY ηN
    (listify k) (GBUILD k) gB (GTB k) (rk k)
    (fun g _ => ⟨listify_max k g, listify_colorable k g, rfl, rfl⟩) (fun g _ => hT g.n)
    (fun g _ => by rw [length_encGraph]; unfold gL; omega)
    (fun g _ => (graph_bounds k g).1)
    (fun g _ => ⟨by rw [gB_eq]; omega, by have := (graph_bounds k g).2.1; omega⟩)
    (fun g _ => (graph_bounds k g).2.2)
    (fun g W _ hW => GBUILD_ht k g W ?_) h
  unfold GW
  have := (graph_bounds k g).2.1
  have : W < 2 ^ W := Nat.lt_two_pow_self
  omega

end KColoringFaster.ListBootstrap


