-- Prove2me | solution 1 for AgnosticTNS.Aux.C56B.corollary_5_6_treewidth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:28:55.015143+00:00
-- url     : https://prove2.me/submissions/b55fe271-4a4b-4b58-992e-682357a47b48

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
import Theorems.hex_20.hex_04.Thm_AgnosticTNS_Aux_S5_corollary_5_6
import Theorems.hex_73.hex_44.Thm_AgnosticTNS_Aux_TW_cc_le_of_tree_decomposition
open Classical
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C56Bpf

theorem clog_pow_le (d χ C : ℕ) (hd : 2 ≤ d) : Nat.clog d (χ ^ C) ≤ C * Nat.clog d χ := by
  apply Nat.clog_le_of_le_pow
  calc χ ^ C ≤ (d ^ Nat.clog d χ) ^ C := Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) χ) C
    _ = d ^ (C * Nat.clog d χ) := by rw [← pow_mul, mul_comm]

theorem max_mul_le (a b : ℕ) : max 1 (a * b) ≤ max 1 a * max 1 b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  rw [max_eq_right (Nat.one_le_iff_ne_zero.2 (by positivity)), max_eq_right ha, max_eq_right hb]

end AgnosticTNS.Aux.C56Bpf

open AgnosticTNS.Aux.C56Bpf in
theorem solution {n : ℕ} {ι : Type} [Fintype ι] (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 2 ≤ n)
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Fin n)) (t : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1) :
    lcGraph d G χ ≤ min n (3 * max 1 (Nat.clog d (χ ^ cc G))) ∧
    max 1 (cc G) ≤ G.maxDegree * (t + 1) - 1 + 1 ∧
    lcGraph d G χ ≤ 3 * (G.maxDegree * (t + 1)) * max 1 (Nat.clog d χ) := by
  have h1 := AgnosticTNS.Aux.S5.corollary_5_6 n d χ G hG hn hd hχ
  have hcc := (AgnosticTNS.Aux.TW.cc_le_of_tree_decomposition G T hT B t hcov hedge hconn hwidth).2
  have hΔ : 1 ≤ G.maxDegree := by
    obtain ⟨u, v, huv⟩ : ∃ u v : Fin n, G.Adj u v := by
      have : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      obtain ⟨p⟩ := hG.preconnected (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
      cases p with
      | cons h _ => exact ⟨_, _, h⟩
    have := G.degree_le_maxDegree u
    have : 0 < G.degree u := G.degree_pos_iff_exists_adj u |>.2 ⟨v, huv⟩
    omega
  have hM : 1 ≤ G.maxDegree * (t + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : max 1 (cc G) ≤ G.maxDegree * (t + 1) - 1 + 1 := by
    rcases Nat.eq_zero_or_pos (cc G) with h0 | h0
    · rw [h0]; omega
    · rw [max_eq_right h0]; omega
  refine ⟨h1, h2, ?_⟩
  calc lcGraph d G χ ≤ 3 * max 1 (Nat.clog d (χ ^ cc G)) := le_trans h1 (min_le_right _ _)
    _ ≤ 3 * max 1 (cc G * Nat.clog d χ) :=
        Nat.mul_le_mul_left _ (max_le_max le_rfl (clog_pow_le d χ (cc G) hd))
    _ ≤ 3 * (max 1 (cc G) * max 1 (Nat.clog d χ)) := Nat.mul_le_mul_left _ (max_mul_le _ _)
    _ ≤ 3 * ((G.maxDegree * (t + 1)) * max 1 (Nat.clog d χ)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        omega
    _ = 3 * (G.maxDegree * (t + 1)) * max 1 (Nat.clog d χ) := by ring
