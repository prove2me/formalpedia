-- Prove2me | solution 1 for IdentifyControl.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:46:19.728679+00:00
-- url     : https://prove2.me/submissions/6f9ba167-3033-421a-892d-d3e0e5ad21df

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Definitions.hex_b0.hex_a1.Def_IdentifyControl_Cor42Program
import Theorems.hex_f0.hex_2e.Thm_IdentifyControl_cor42_phaseA
import Theorems.hex_23.hex_3a.Thm_IdentifyControl_cor42_phaseB

set_option autoImplicit false

namespace IC42S
open IdentifyControl

lemma step_end' (P : Program) (O : Oracle) (st : RAMState) (h : P.length ≤ st.pc) :
    step P O st = st := by
  simp [step, List.getElem?_eq_none h]

lemma iterate_end' (P : Program) (O : Oracle) (st : RAMState) (h : P.length ≤ st.pc) (n : ℕ) :
    (step P O)^[n] st = st := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, step_end' P O st h]

lemma time42 (n m : ℕ) :
    (40 * (m + n) + 200) + ((4 * (n * n) + 5 * n + 10) + ((n * (m * (9 * n + 14) + 8) + 3) +
      ((m * (4 * n + 26) + 4 * n + 12) + ((m * 7 + 6) +
      ((m * (m * (n * 28 + 40) + n * 22 + 82) + 2) + (m * 24 + 100)))))) ≤
      (n + m) ^ 100000 + 100000 := by
  set Y := n + m + 1 with hY
  have hn : n ≤ Y := by omega
  have hm : m ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have q1 : n * n ≤ Y * Y := Nat.mul_le_mul hn hn
  have q2 : m * n ≤ Y * Y := Nat.mul_le_mul hm hn
  have q3 : m * m ≤ Y * Y := Nat.mul_le_mul hm hm
  have q4 : n * (m * n) ≤ Y * (Y * Y) := Nat.mul_le_mul hn q2
  have q5 : m * (m * n) ≤ Y * (Y * Y) := Nat.mul_le_mul hm q2
  have r1 : Y ≤ Y * (Y * Y) := by
    have : 1 ≤ Y * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc Y = Y * 1 := (mul_one Y).symm
      _ ≤ Y * (Y * Y) := Nat.mul_le_mul_left Y this
  have r2 : Y * Y ≤ Y * (Y * Y) := by
    calc Y * Y = Y * Y * 1 := (mul_one _).symm
      _ ≤ Y * Y * Y := Nat.mul_le_mul_left _ hY1
      _ = Y * (Y * Y) := by rw [Nat.mul_assoc]
  have r3 : 1 ≤ Y * (Y * Y) := le_trans hY1 r1
  have e1 : n * (m * (9 * n + 14) + 8) = 9 * (n * (m * n)) + 14 * (m * n) + 8 * n := by ring
  have e2 : m * (4 * n + 26) = 4 * (m * n) + 26 * m := by ring
  have e3 : m * (m * (n * 28 + 40) + n * 22 + 82) =
      28 * (m * (m * n)) + 40 * (m * m) + 22 * (m * n) + 82 * m := by ring
  have step2 : (40 * (m + n) + 200) + ((4 * (n * n) + 5 * n + 10) + ((n * (m * (9 * n + 14) + 8) + 3) +
      ((m * (4 * n + 26) + 4 * n + 12) + ((m * 7 + 6) +
      ((m * (m * (n * 28 + 40) + n * 22 + 82) + 2) + (m * 24 + 100)))))) ≤ 1000 * (Y * (Y * Y)) := by
    rw [e1, e2, e3]; omega
  have step3 : 1000 * (Y * (Y * Y)) ≤ (n + m) ^ 100000 + 100000 := by
    rcases Nat.lt_or_ge (n + m) 2 with h | h
    · have : Y ≤ 2 := by omega
      have : Y * (Y * Y) ≤ 2 * (2 * 2) := Nat.mul_le_mul this (Nat.mul_le_mul this this)
      omega
    · set N := n + m with hN
      have hYm : Y ≤ N ^ 2 := by
        have : 2 * N ≤ N * N := Nat.mul_le_mul_right N h
        rw [pow_two]; omega
      have a0 : Y * (Y * Y) ≤ N ^ 2 * (N ^ 2 * N ^ 2) := Nat.mul_le_mul hYm (Nat.mul_le_mul hYm hYm)
      have a1 : 2 ^ 10 ≤ N ^ 10 := Nat.pow_le_pow_left h 10
      have c : 1000 * (Y * (Y * Y)) ≤ N ^ 10 * (N ^ 2 * (N ^ 2 * N ^ 2)) :=
        Nat.mul_le_mul (by norm_num at a1; omega) a0
      have e : N ^ 10 * (N ^ 2 * (N ^ 2 * N ^ 2)) = N ^ 16 := by ring
      have a2 : N ^ 16 ≤ N ^ 100000 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  omega

end IC42S

open IdentifyControl

theorem solution :
    ∃ (P : Program) (c : ℕ), ∀ (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ),
      HaltsWithin P noOracle (graphInput G s t w).1 (graphInput G s t w).2
          ((G.n + G.arcs.length) ^ c + c) ∧
      IsIdentifying (G.toDigraph.Xflow s t)
          (outputSet P noOracle (graphInput G s t w).1 (graphInput G s t w).2
            ((G.n + G.arcs.length) ^ c + c) G.arcs.length) ∧
      ∀ S' : Finset (Fin G.arcs.length), IsIdentifying (G.toDigraph.Xflow s t) S' →
        ∑ e ∈ outputSet P noOracle (graphInput G s t w).1 (graphInput G s t w).2
            ((G.n + G.arcs.length) ^ c + c) G.arcs.length, w e ≤ ∑ e ∈ S', w e := by
  refine ⟨IC42P.P42, 100000, fun G s t w => ?_⟩
  have hT := IC42S.time42 G.n G.arcs.length
  generalize (G.n + G.arcs.length) ^ 100000 + 100000 = T at hT ⊢
  obtain ⟨T1, u, h1, hT1, hL, hD⟩ := cor42_phaseA G s t w
  obtain ⟨T2, u', h2, hT2, hopt⟩ := cor42_phaseB G s t w u hL hD
  have hst : stateAt IC42P.P42 noOracle (graphInput G s t w).1 (graphInput G s t w).2 T =
      ⟨IC42P.P42.length, u'.R, u'.N⟩ := by
    unfold stateAt
    rw [show T = (T - (T2 + T1)) + (T2 + T1) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, h1, h2]
    exact IC42S.iterate_end' _ _ _ (le_refl _) _
  have hO : ∀ e : Fin G.arcs.length, e ∈ outputSet IC42P.P42 noOracle (graphInput G s t w).1
      (graphInput G s t w).2 T G.arcs.length ↔ u'.N e.val ≠ 0 := fun e => by
    simp [outputSet, hst]
  obtain ⟨hid, hmin⟩ := hopt _ hO
  refine ⟨?_, hid, hmin⟩
  unfold HaltsWithin IsHalted
  left; rw [hst]; simp
