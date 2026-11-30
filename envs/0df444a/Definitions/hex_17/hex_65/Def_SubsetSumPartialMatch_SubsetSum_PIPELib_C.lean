-- Prove2me | Definitions.hex_17.hex_65.Def_SubsetSumPartialMatch_SubsetSum_PIPELib_C
-- name    : SubsetSumPartialMatch_SubsetSum_PIPELib_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:25:14.715788+00:00
-- url     : https://prove2.me/theorems/17652a17-6604-445e-a4c4-97583f8c01f3
-- title:
--   Pipeline library III: second-stage call, head test, abort test and answer assembly
-- statement:
--   Code blocks with proved specifications for the logarithmic-cost RAM that finish the composed program of one attempt.
--
--   1. **Second stage.** A deterministic program $Q$ with output $o_Q$ on $o_E$ and cost at most $T_Q$ is simulated inside frame $2$.
--
--   2. **Head test and answer.** If $o_Q$ is non-empty with head $1$, the block writes the answer $1, o_Q[1], \dots, o_Q[k]$ with $k=\min(n,|o_Q|-1)$, i.e. $1$ followed by the first $n$ words after the head; otherwise it outputs the word list $[0]$ (no solution). The cost is $O\big((\log K)^2 + W_0 + n(\log K + W_q) + W_q\big)$, with $W_0, W_q$ bounding the bit lengths of the words of $o_Q$.
--
--   3. **Abort test.** The middle block reads the length and first word of $o_E$ and runs the continuation (copy $o_E$, call $Q$, head test) unless $o_E = [-1]$, the abort output, in which case it outputs $[0]$.
--
--   **Formalization Note** The specifications are stated for an abstract continuation result, so that the abort case and the continue case of the attempt are both derived from one lemma (`spec_MID_gen`).
-- source:
--   Proof infrastructure for the composition of the two stages of one attempt in the proof of Theorem 2.2 (p. 14: an attempt draws h, generates the surviving records by Lemma 2.7, and runs Lemma 2.8), mission 'Subset Sum via Partial Match'; RAM model: platform definition SubsetSumPartialMatch_SubsetSum_RAM (logarithmic-cost RAM, Cook--Reckhow 1973). Built on SubsetSumPartialMatch_SubsetSum_RAMLib_{Core,Growth,Sim,Util}.

import Mathlib
import Definitions.hex_be.hex_6f.Def_SubsetSumPartialMatch_SubsetSum_PIPELib_B
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface


/-! PIPE part F: the output stage (head test, building the answer, epilogue). -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem wordLen_initMem_le (inp : List ℤ) (k : ℕ) (hk : 1 ≤ k) :
    wordLen (initMem inp k) ≤ wordsLen inp + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show wordLen (inp.getD j 0) ≤ wordsLen inp + 1
  by_cases hj : j < inp.length
  · rw [List.getD_eq_getElem _ _ hj]
    have : wordLen inp[j] ≤ wordsLen inp :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))
    omega
  · rw [List.getD_eq_default _ _ (by omega), wordLen_zero]; omega

def nosolIs : List Instr := [.const 0 1, .const 1 0]
def NOSOL : Block := S1 nosolIs

theorem NOSOL_noRand : NOSOL.NoRand := Block.noRand_straight (by simp [nosolIs])

theorem spec_NOSOL (ω : ℕ → Bool) :
    Spec ω NOSOL (fun _ => True)
      (fun c c' => outputOf c' = noSolutionWords ∧ c'.coins = c.coins ∧ c'.cost ≤ c.cost + 30) := by
  refine (spec_straight ω nosolIs (by simp [nosolIs, Instr.NonJump])).conseq (fun _ _ _ => trivial) ?_
  rintro c c' _ _ _ rfl
  refine ⟨?_, by simp [nosolIs, execs, exec, Config.write], ?_⟩
  · apply outputOf_of_listAt (l := [0])
    · simp [nosolIs, execs, exec, Config.write]
    · intro i hi; simp at hi; subst hi; simp [nosolIs, execs, exec, Config.write]
  · simp only [nosolIs, execs, exec, Config.write]
    have := a6 (d := 0) (by norm_num); have := a6 (d := 1) (by norm_num)
    simp only [wordLen_one, wordLen_zero]; omega

def ldQ0 : List Instr := [.const 26 2, .add 20 0 26, .load 16 20]

theorem ldQ0_exec (ω : ℕ → Bool) (c : Config) (K : ℕ) (h0 : c.mem 0 = K) (hK : 32 ≤ K) :
    (execs ldQ0 ω c).mem 16 = c.mem (frameAddr K 2 0) ∧
    (execs ldQ0 ω c).mem 20 = frameAddr K 2 0 ∧
    (∀ x, x ≠ 16 → x ≠ 20 → x ≠ 26 → (execs ldQ0 ω c).mem x = c.mem x) ∧
    (execs ldQ0 ω c).coins = c.coins ∧
    (execs ldQ0 ω c).cost ≤ c.cost + 60 + 2 * wordLen (K : ℤ) + wordLen (c.mem (frameAddr K 2 0)) := by
  have hf : frameAddr K 2 0 = K + 2 := by unfold frameAddr; ring
  have e : ((K : ℤ) + 2).natAbs = K + 2 := by omega
  rw [hf]
  simp (config := { decide := true }) only [ldQ0, execs_cons, execs_nil, exec, Config.write,
    Function.update_apply, h0, e, if_true, if_false]
  have n1 : K + 2 ≠ 26 := by omega
  have n2 : K + 2 ≠ 20 := by omega
  simp only [n1, n2, if_false]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d => by simp [a, b, d], trivial, ?_⟩
  have := wordLen_add_le (K : ℤ) 2
  have := a6 (d := 26) (by norm_num); have := a6 (d := 20) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 16) (by norm_num)
  have : wordLen (2 : ℤ) = 3 := by decide
  push_cast at *
  omega

def ldQ1 : List Instr := [.add 20 20 0, .load 17 20, .sub 22 17 4, .const 21 1, .sub 23 21 17]

theorem ldQ1_exec (ω : ℕ → Bool) (c : Config) (K : ℕ) (h0 : c.mem 0 = K) (h4 : c.mem 4 = 1)
    (h20 : c.mem 20 = frameAddr K 2 0) (hK : 32 ≤ K) :
    (execs ldQ1 ω c).mem 22 = c.mem (frameAddr K 2 1) - 1 ∧
    (execs ldQ1 ω c).mem 23 = 1 - c.mem (frameAddr K 2 1) ∧
    (∀ x, x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → (execs ldQ1 ω c).mem x = c.mem x) ∧
    (execs ldQ1 ω c).coins = c.coins ∧
    (execs ldQ1 ω c).cost ≤ c.cost + 100 + 4 * wordLen (K : ℤ) +
      4 * wordLen (c.mem (frameAddr K 2 1)) := by
  have hf : frameAddr K 2 1 = (K + 2) + K := by unfold frameAddr; ring
  have hf0 : frameAddr K 2 0 = K + 2 := by unfold frameAddr; ring
  rw [hf0] at h20
  have e : ((((K + 2 : ℕ) : ℤ)) + K).natAbs = K + 2 + K := by omega
  rw [hf]
  simp (config := { decide := true }) only [ldQ1, execs_cons, execs_nil, exec, Config.write,
    Function.update_apply, h0, h4, h20, e, if_true, if_false]
  have n1 : K + 2 + K ≠ 20 := by omega
  have n2 : K + 2 + K ≠ 17 := by omega
  simp only [n1, n2, if_false]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d e f => by simp [a, b, d, e, f], trivial, ?_⟩
  have := wordLen_add_le ((K + 2 : ℕ) : ℤ) (K : ℤ)
  have : wordLen ((K + 2 : ℕ) : ℤ) ≤ wordLen (K : ℤ) + 3 := by
    have := wordLen_add_le (K : ℤ) 2; push_cast; rw [show wordLen (2 : ℤ) = 3 by decide] at this; omega
  have := wordLen_sub_le (c.mem (K + 2 + K)) 1
  have := wordLen_sub_le 1 (c.mem (K + 2 + K))
  have := a6 (d := 17) (by norm_num); have := a6 (d := 20) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 21) (by norm_num); have := a6 (d := 22) (by norm_num)
  have := a6 (d := 23) (by norm_num)
  simp only [wordLen_one] at *
  omega

def kA : List Instr := [.const 25 0, .sub 24 16 4, .sub 24 24 1]

theorem kA_exec (ω : ℕ → Bool) (c : Config) (h4 : c.mem 4 = 1) :
    (execs kA ω c).mem 24 = c.mem 16 - 1 - c.mem 1 ∧ (execs kA ω c).mem 25 = 0 ∧
    (∀ x, x ≠ 24 → x ≠ 25 → (execs kA ω c).mem x = c.mem x) ∧
    (execs kA ω c).coins = c.coins ∧
    (execs kA ω c).cost ≤ c.cost + 60 + 2 * wordLen (c.mem 16) + wordLen (c.mem 1) := by
  simp (config := { decide := true }) only [kA, execs_cons, execs_nil, exec, Config.write,
    Function.update_apply, h4, if_true, if_false]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b => by simp [a, b], trivial, ?_⟩
  have := wordLen_sub_le (c.mem 16) 1
  have := a6 (d := 24) (by norm_num); have := a6 (d := 25) (by norm_num)
  have := a6 (d := 16) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 1) (by norm_num)
  simp only [wordLen_one, wordLen_zero] at *
  omega

def kB1 : List Instr := [.add 27 1 25]
def kB2 : List Instr := [.sub 27 16 4]

theorem kB1_exec (ω : ℕ → Bool) (c : Config) (h25 : c.mem 25 = 0) :
    (execs kB1 ω c).mem 27 = c.mem 1 ∧ (∀ x, x ≠ 27 → (execs kB1 ω c).mem x = c.mem x) ∧
    (execs kB1 ω c).coins = c.coins ∧ (execs kB1 ω c).cost ≤ c.cost + 30 + wordLen (c.mem 1) := by
  simp (config := { decide := true }) only [kB1, execs_cons, execs_nil, exec, Config.write,
    Function.update_apply, h25, if_true, if_false]
  refine ⟨by simp, fun x a => by simp [a], trivial, ?_⟩
  have := a6 (d := 27) (by norm_num); have := a6 (d := 25) (by norm_num)
  have := a6 (d := 1) (by norm_num)
  simp only [wordLen_zero]; omega

theorem kB2_exec (ω : ℕ → Bool) (c : Config) (h4 : c.mem 4 = 1) :
    (execs kB2 ω c).mem 27 = c.mem 16 - 1 ∧ (∀ x, x ≠ 27 → (execs kB2 ω c).mem x = c.mem x) ∧
    (execs kB2 ω c).coins = c.coins ∧ (execs kB2 ω c).cost ≤ c.cost + 30 + wordLen (c.mem 16) := by
  simp (config := { decide := true }) only [kB2, execs_cons, execs_nil, exec, Config.write,
    Function.update_apply, h4, if_true, if_false]
  refine ⟨by simp, fun x a => by simp [a], trivial, ?_⟩
  have := a6 (d := 27) (by norm_num); have := a6 (d := 16) (by norm_num)
  have := a6 (d := 4) (by norm_num)
  simp only [wordLen_one]; omega

def bA : List Instr := [.add 28 27 4, .const 26 3, .add 20 0 26, .add 19 20 0, .add 12 19 0,
  .const 26 2, .add 11 0 0, .add 11 11 0, .add 11 11 26, .add 15 0 25, .add 14 27 25,
  .store 20 28, .store 19 4]

theorem bA_exec (ω : ℕ → Bool) (c : Config) (K k : ℕ) (h0 : c.mem 0 = K) (h4 : c.mem 4 = 1)
    (h27 : c.mem 27 = k) (h25 : c.mem 25 = 0) (hK : 32 ≤ K) (hk : k ≤ K) :
    (execs bA ω c).mem (frameAddr K 3 0) = (k + 1 : ℕ) ∧
    (execs bA ω c).mem (frameAddr K 3 1) = 1 ∧
    (execs bA ω c).mem 12 = frameAddr K 3 2 ∧ (execs bA ω c).mem 11 = frameAddr K 2 2 ∧
    (execs bA ω c).mem 15 = K ∧ (execs bA ω c).mem 14 = k ∧
    (∀ x, x ≠ 28 → x ≠ 26 → x ≠ 20 → x ≠ 19 → x ≠ 12 → x ≠ 11 → x ≠ 15 → x ≠ 14 →
      x ≠ frameAddr K 3 0 → x ≠ frameAddr K 3 1 → (execs bA ω c).mem x = c.mem x) ∧
    (execs bA ω c).coins = c.coins ∧
    (execs bA ω c).cost ≤ c.cost + 400 + 30 * wordLen (K : ℤ) := by
  have f0 : frameAddr K 3 0 = K + 3 := by unfold frameAddr; ring
  have f1 : frameAddr K 3 1 = K + 3 + K := by unfold frameAddr; ring
  have f2 : frameAddr K 3 2 = K + 3 + K + K := by unfold frameAddr; ring
  have f22 : frameAddr K 2 2 = K + K + K + 2 := by unfold frameAddr; ring
  rw [f0, f1, f2, f22]
  have e1 : ((K : ℤ) + 3).natAbs = K + 3 := by omega
  have e2 : ((K : ℤ) + 3 + K).natAbs = K + 3 + K := by omega
  simp (disch := omega) only [bA, execs_cons, execs_nil, exec, Config.write,
    Function.update_self, Function.update_of_ne, h0, h4, h27, h25, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x a b d e f g h i j l => ?_, trivial, ?_⟩
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | rfl | simp (disch := omega) only [Function.update_of_ne]
  · have wK3 : wordLen ((K : ℤ) + 3) ≤ wordLen (K : ℤ) + 3 := by
      have := wordLen_add_le (K : ℤ) 3; rw [show wordLen (3 : ℤ) = 3 by decide] at this; omega
    have m2 : wordLen ((K : ℤ) + 3 + K) ≤ wordLen (K : ℤ) + 6 := by
      have h1 := wordLen_mul_le_add 2 (K : ℤ)
      have h2 := wordLen_add_le (2 * (K : ℤ)) 3
      rw [show (K : ℤ) + 3 + K = 2 * K + 3 by ring]
      rw [show wordLen (2 : ℤ) = 3 by decide] at h1; rw [show wordLen (3 : ℤ) = 3 by decide] at h2
      omega
    have w3 : wordLen ((K : ℤ) + K + K) ≤ wordLen (K : ℤ) + 3 := by
      have := wordLen_mul_le_add 3 (K : ℤ)
      rw [show (K : ℤ) + K + K = 3 * K by ring]; rw [show wordLen (3 : ℤ) = 3 by decide] at this
      omega
    have w2 := wordLen_add_le (K : ℤ) (K : ℤ)
    have wk : wordLen (k : ℤ) ≤ wordLen (K : ℤ) := wl_nat_le hk
    have wk1 : wordLen ((k : ℤ) + 1) ≤ wordLen (K : ℤ) + 2 := by
      have := wordLen_add_le (k : ℤ) 1; simp only [wordLen_one] at this; omega
    have := a6 (d := 28) (by norm_num); have := a6 (d := 27) (by norm_num)
    have := a6 (d := 4) (by norm_num); have := a6 (d := 26) (by norm_num)
    have := a6 (d := 20) (by norm_num); have := a6 (d := 0) (by norm_num)
    have := a6 (d := 19) (by norm_num); have := a6 (d := 12) (by norm_num)
    have := a6 (d := 11) (by norm_num); have := a6 (d := 15) (by norm_num)
    have := a6 (d := 25) (by norm_num); have := a6 (d := 14) (by norm_num)
    rw [show wordLen (3 : ℤ) = 3 by decide, show wordLen (2 : ℤ) = 3 by decide, wordLen_one,
      wordLen_zero]
    omega

def eA : List Instr := [.const 26 21, .mul 20 26 0, .add 20 20 4, .const 26 22, .mul 19 26 0,
  .add 19 19 4, .const 26 3, .store 20 1, .store 19 26]

theorem eA_exec (ω : ℕ → Bool) (c : Config) (K : ℕ) (h0 : c.mem 0 = K) (h4 : c.mem 4 = 1)
    (hK : 32 ≤ K) :
    (execs eA ω c).mem 0 = K ∧
    (execs eA ω c).mem (frameAddr K 1 20) = c.mem 1 ∧
    (execs eA ω c).mem (frameAddr K 1 21) = 3 ∧
    (∀ x, x ≠ 26 → x ≠ 20 → x ≠ 19 → x ≠ frameAddr K 1 20 → x ≠ frameAddr K 1 21 →
      (execs eA ω c).mem x = c.mem x) ∧
    (execs eA ω c).coins = c.coins ∧
    (execs eA ω c).cost ≤ c.cost + 300 + 30 * wordLen (K : ℤ) + wordLen (c.mem 1) := by
  have f0 : frameAddr K 1 20 = 21 * K + 1 := by unfold frameAddr; ring
  have f1 : frameAddr K 1 21 = 22 * K + 1 := by unfold frameAddr; ring
  rw [f0, f1]
  have e1 : ((21 : ℤ) * K + 1).natAbs = 21 * K + 1 := by omega
  have e2 : ((22 : ℤ) * K + 1).natAbs = 22 * K + 1 := by omega
  simp (disch := omega) only [eA, execs_cons, execs_nil, exec, Config.write,
    Function.update_self, Function.update_of_ne, h0, h4, e1, e2]
  refine ⟨?_, ?_, ?_, fun x a b d e f => ?_, trivial, ?_⟩
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | trivial | rfl | (push_cast; ring) | simp | omega
  · first | rfl | simp (disch := omega) only [Function.update_of_ne]
  · have w21 := wordLen_mul_le_add 21 (K : ℤ)
    have w22 := wordLen_mul_le_add 22 (K : ℤ)
    have a1 := wordLen_add_le (21 * (K : ℤ)) 1
    have a2 := wordLen_add_le (22 * (K : ℤ)) 1
    have m21 := wordLen_mul_le 21 (K : ℤ)
    have m22 := wordLen_mul_le 22 (K : ℤ)
    have := a6 (d := 26) (by norm_num); have := a6 (d := 20) (by norm_num)
    have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
    have := a6 (d := 19) (by norm_num); have := a6 (d := 1) (by norm_num)
    rw [show wordLen (21 : ℤ) = 6 by decide, show wordLen (22 : ℤ) = 6 by decide,
      show wordLen (3 : ℤ) = 3 by decide, wordLen_one] at *
    omega

theorem spec_epi' (ω : ℕ → Bool) (K n ℓ Wv : ℕ) (hK : 32 ≤ K) (hnK : n + 13 ≤ K)
    (hℓ : ℓ ≤ n + 9) :
    Spec ω (epiCode 20 21)
      (fun c => c.mem 0 = K ∧ c.mem (frameAddr K 1 20) = n ∧ c.mem (frameAddr K 1 21) = (3 : ℕ) ∧
        c.mem (frameAddr K 3 0) = ℓ ∧ ∀ i < n + 10, wordLen (c.mem (frameAddr K 3 i)) ≤ Wv)
      (fun c c' => outputOf c' = (List.range ℓ).map (fun i => c.mem (frameAddr K 3 (i + 1))) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + 30 * (wordLen (K : ℤ) + 60) ^ 2 + 40 * Wv +
          n * (20 * wordLen (K : ℤ) + 2 * Wv + 400)) := by
  refine (spec_epiCode ω K 20 21 n 3 ℓ Wv (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega) hℓ).conseq (fun _ _ h => h) ?_
  rintro c c' _ _ _ ⟨h1, h2, h3⟩
  refine ⟨h1, h2, le_trans h3 ?_⟩
  set D := wordLen (K : ℤ) with hD
  have p1 : Pc K (wordLen (n : ℤ)) ≤ 4 * (D + 60) ^ 2 := by
    unfold Pc; have := wl_nat_le (show n ≤ K by omega); rw [← hD] at *; nlinarith
  have hD3 : 3 ≤ D := by
    have := wl_nat_le (show 32 ≤ K from hK); rw [← hD] at this
    have : wordLen ((32 : ℕ) : ℤ) = 7 := by decide
    omega
  have p2 : Pc K (wordLen ((3 : ℕ) : ℤ)) ≤ 4 * (D + 60) ^ 2 := by
    unfold Pc; have : wordLen ((3 : ℕ) : ℤ) = 3 := by decide
    rw [this, ← hD]; nlinarith
  have f10 := wl_frameAddr_le' K 3 10 (by omega) (by omega)
  have f9 := wl_frameAddr_le' K 3 9 (by omega) (by omega)
  have wn : wordLen (((n + 13) * K : ℕ) : ℤ) ≤ 2 * D := by
    have h1 := wordLen_mul_le_add ((n + 13 : ℕ) : ℤ) (K : ℤ)
    have h2 := wl_nat_le (show n + 13 ≤ K by omega)
    push_cast at h1 h2 ⊢; rw [← hD] at *; omega
  have fc : forCost 7 4 n ≤ 41 + 3 * D := by
    unfold forCost
    have := a6 (d := 7) (by norm_num); have := a6 (d := 4) (by norm_num)
    have := wl_nat_le (show n ≤ K by omega); rw [← hD] at *; omega
  have a7 := a6 (d := 7) (by norm_num)
  rw [← hD] at f10 f9
  have hn : n * (7 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wv + 300 + forCost 7 4 n) ≤
      n * (20 * D + 2 * Wv + 400) := Nat.mul_le_mul_left _ (by omega)
  have sq : 120 * D + 3600 ≤ (D + 60) ^ 2 := by nlinarith
  clear h1 h2
  generalize Pc K (wordLen (n : ℤ)) = P1 at *
  generalize Pc K (wordLen ((3 : ℕ) : ℤ)) = P2 at *
  generalize n * (7 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wv + 300 + forCost 7 4 n) = X at *
  generalize n * (20 * D + 2 * Wv + 400) = Y at *
  generalize (D + 60) ^ 2 = Z at *
  generalize wordLen ((frameAddr K 3 10 : ℕ) : ℤ) = F10 at *
  generalize wordLen ((frameAddr K 3 9 : ℕ) : ℤ) = F9 at *
  generalize adrLen 7 = A7 at *
  generalize c'.cost = C' at *
  generalize c.cost = C at *
  linarith

theorem spec_kIte (ω : ℕ → Bool) (n W0 D : ℕ) (q0 : ℤ) (hq : 0 < q0) (hW0 : wordLen q0 ≤ W0)
    (hn : wordLen (n : ℤ) ≤ D) (c₁ : Config) (h4 : c₁.mem 4 = 1) (h1 : c₁.mem 1 = n)
    (h16 : c₁.mem 16 = q0) (h24 : c₁.mem 24 = q0 - 1 - n) (h25 : c₁.mem 25 = 0) :
    Spec ω (Block.ite 24 (S1 kB1) (S1 kB2)) (fun c => c = c₁)
      (fun _ c' => c'.mem 27 = ((min n (q0.toNat - 1) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 27 → c'.mem x = c₁.mem x) ∧ c'.coins = c₁.coins ∧
        c'.cost ≤ c₁.cost + 50 + 2 * D + 2 * W0) := by
  have hI := spec_ite (ω := ω) (r := 24)
    (spec_straight ω kB1 (by simp [kB1, Instr.NonJump])) (spec_straight ω kB2 (by simp [kB2, Instr.NonJump]))
    (pre := fun c => c = c₁) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  refine hI.conseq (fun _ _ h => h) ?_
  have wt : wordLen (c₁.mem 24) ≤ W0 + D + 2 := by
    rw [h24]
    have := wordLen_sub_le (q0 - 1) (n : ℤ); have := wordLen_sub_le q0 1
    simp only [wordLen_one] at *; omega
  have a24 := a6 (d := 24) (by norm_num)
  rintro c c' _ _ rfl (⟨hp, rfl⟩ | ⟨hp, c₂, _, rfl, rfl⟩)
  · generalize hct : c.tick (testCost 24 c) = ct
    have ctm : ct.mem = c.mem := by rw [← hct]; rfl
    have ctc : ct.cost = c.cost + testCost 24 c := by rw [← hct]; rfl
    have ctco : ct.coins = c.coins := by rw [← hct]; rfl
    obtain ⟨m27, mk, mco, mcost⟩ := kB1_exec ω ct (by rw [ctm]; exact h25)
    rw [h24] at hp
    refine ⟨?_, fun x hx => ?_, ?_, ?_⟩
    · show (execs kB1 ω ct).mem 27 = _
      rw [m27, ctm, h1]; congr 1; omega
    · show (execs kB1 ω ct).mem x = _; rw [mk x hx, ctm]
    · show (execs kB1 ω ct).coins = _; rw [mco, ctco]
    · show (execs kB1 ω ct).cost ≤ _
      rw [ctm, h1] at mcost; rw [ctc] at mcost; unfold testCost at mcost; omega
  · generalize hct : c.tick (testCost 24 c) = ct
    have ctm : ct.mem = c.mem := by rw [← hct]; rfl
    have ctc : ct.cost = c.cost + testCost 24 c := by rw [← hct]; rfl
    have ctco : ct.coins = c.coins := by rw [← hct]; rfl
    obtain ⟨m27, mk, mco, mcost⟩ := kB2_exec ω ct (by rw [ctm]; exact h4)
    rw [h24] at hp
    refine ⟨?_, fun x hx => ?_, ?_, ?_⟩
    · show (execs kB2 ω ct).mem 27 = _
      rw [m27, ctm, h16]; push_cast; omega
    · show (execs kB2 ω ct).mem x = _; rw [mk x hx, ctm]
    · show (execs kB2 ω ct).coins = _; rw [mco, ctco]
    · show (execs kB2 ω ct).cost + 1 ≤ _
      rw [ctm, h16] at mcost; rw [ctc] at mcost; unfold testCost at mcost; omega

def OUT : Block := (S1 kA).seq ((Block.ite 24 (S1 kB1) (S1 kB2)).seq ((S1 bA).seq
  (pcopy.seq ((S1 eA).seq (epiCode 20 21)))))

def outCost (n D W0 Wq : ℕ) : ℕ :=
  1000 + 150 * D + 4 * W0 + 30 * (D + 60) ^ 2 + 40 * Wq + n * (600 + 40 * D + 4 * Wq)

/-- High cells other than frame 3 and two registers of frame 1 are untouched. -/
def HiKept (K : ℕ) (c₀ c : Config) : Prop :=
  ∀ x, 32 ≤ x → (∀ i, x ≠ frameAddr K 3 i) → x ≠ frameAddr K 1 20 → x ≠ frameAddr K 1 21 →
    c.mem x = c₀.mem x

theorem spec_OUT (ω : ℕ → Bool) (K n : ℕ) (qm : ℕ → ℤ) (oQ : List ℤ)
    (hout : outputOf ⟨0, qm, 0, 0⟩ = oQ) (hpos : 0 < qm 0) (W0 Wq : ℕ)
    (hW0 : wordLen (qm 0) ≤ W0) (hWq : ∀ a, 1 ≤ a → wordLen (qm a) ≤ Wq)
    (hK : 32 ≤ K) (hnK : n + 13 ≤ K) (c₀ : Config) (h0 : c₀.mem 0 = K) (h4 : c₀.mem 4 = 1)
    (h1 : c₀.mem 1 = n) (h16 : c₀.mem 16 = qm 0)
    (hf2 : ∀ i, c₀.mem (frameAddr K 2 i) = qm i) (hf3 : ∀ i, c₀.mem (frameAddr K 3 i) = 0) :
    Spec ω OUT (fun c => c = c₀)
      (fun _ c' => outputOf c' = 1 :: (oQ.drop 1).take n ∧ c'.coins = c₀.coins ∧
        c'.cost ≤ c₀.cost + outCost n (wordLen (K : ℤ)) W0 Wq) := by
  obtain ⟨D, hD⟩ : ∃ D, D = wordLen (K : ℤ) := ⟨_, rfl⟩
  rw [← hD]
  obtain ⟨hl, hcell⟩ := outputOf_cells hout
  have hlen : oQ.length = (qm 0).toNat := hl.symm
  have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
  have hDn : wordLen (n : ℤ) ≤ D := by rw [hD]; exact wl_nat_le (by omega)
  have hDK : ∀ x : ℕ, x ≤ K → wordLen (x : ℤ) ≤ D := fun x hx => by rw [hD]; exact wl_nat_le hx
  obtain ⟨k, hk⟩ : ∃ k, k = min n ((qm 0).toNat - 1) := ⟨_, rfl⟩
  have hkn : k ≤ n := by rw [hk]; exact min_le_left _ _
  have hkl : k ≤ oQ.length - 1 := by rw [hk, hlen]; exact min_le_right _ _
  have hK0 : 0 < K := by omega
  -- stage 1: kA
  obtain ⟨a24, a25, akept, aco, acost⟩ := kA_exec ω c₀ h4
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Config, c₁ = { execs kA ω c₀ with pc := 0 } := ⟨_, rfl⟩
  have m₁ : c₁.mem = (execs kA ω c₀).mem := by rw [hc₁]
  have co₁ : c₁.coins = c₀.coins := by rw [hc₁]; exact aco
  have cost₁ : c₁.cost ≤ c₀.cost + 60 + 2 * W0 + D := by
    have : c₁.cost = (execs kA ω c₀).cost := by rw [hc₁]
    rw [this]; rw [h16, h1] at acost; omega
  have k₁ : ∀ x, x ≠ 24 → x ≠ 25 → c₁.mem x = c₀.mem x := fun x h h' => by
    rw [m₁]; exact akept x h h'
  have st1 : Spec ω (S1 kA) (fun c => c = c₀) (fun _ c' => c' = c₁) :=
    spec_straight' kA (by simp [kA, Instr.NonJump]) (fun c hc => by rw [hc, hc₁])
  have st2 := spec_kIte ω n W0 D (qm 0) hpos hW0 hDn c₁
    (by rw [k₁ 4 (by decide) (by decide), h4]) (by rw [k₁ 1 (by decide) (by decide), h1])
    (by rw [k₁ 16 (by decide) (by decide), h16]) (by rw [m₁, a24, h16, h1])
    (by rw [m₁, a25])
  refine spec_seq' st1 (spec_seq' st2 (Spec.of_forall fun c₂ _ ⟨h27, k₂, co₂, cost₂⟩ => ?_))
  rw [← hk] at h27
  have e0 : ∀ x, x ≠ 24 → x ≠ 25 → x ≠ 27 → c₂.mem x = c₀.mem x := fun x a b d => by
    rw [k₂ x d, k₁ x a b]
  have c2_25 : c₂.mem 25 = 0 := by rw [k₂ 25 (by decide), m₁, a25]
  -- stage 3: bA
  obtain ⟨b30, b31, b12, b11, b15, b14, bkept, bco, bcost⟩ := bA_exec ω c₂ K k
    (by rw [e0 0 (by decide) (by decide) (by decide), h0])
    (by rw [e0 4 (by decide) (by decide) (by decide), h4]) h27 c2_25 hK (by omega)
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : Config, c₃ = { execs bA ω c₂ with pc := 0 } := ⟨_, rfl⟩
  have m₃ : c₃.mem = (execs bA ω c₂).mem := by rw [hc₃]
  have co₃ : c₃.coins = c₂.coins := by rw [hc₃]; exact bco
  have cost₃ : c₃.cost ≤ c₂.cost + 400 + 30 * D := by
    have : c₃.cost = (execs bA ω c₂).cost := by rw [hc₃]
    rw [this, hD]; exact bcost
  have st3 : Spec ω (S1 bA) (fun c => c = c₂) (fun _ c' => c' = c₃) :=
    spec_straight' bA (by simp [bA, Instr.NonJump]) (fun c hc => by rw [hc, hc₃])
  have k₃ : ∀ x, x < 11 → c₃.mem x = c₀.mem x := fun x hx => by
    rw [m₃, bkept x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by have := hF 3 0; omega) (by have := hF 3 1; omega),
      e0 x (by omega) (by omega) (by omega)]
  have f2₃ : ∀ i, c₃.mem (frameAddr K 2 i) = qm i := fun i => by
    have := hF 2 i
    rw [m₃, bkept _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (frameAddr_ne_frame (by omega) (by omega) (by decide))
      (frameAddr_ne_frame (by omega) (by omega) (by decide)),
      e0 _ (by omega) (by omega) (by omega), hf2]
  have f3₃ : ∀ i, 2 ≤ i → c₃.mem (frameAddr K 3 i) = 0 := fun i hi => by
    have := hF 3 i
    rw [m₃, bkept _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun e => by have := frameAddr_inj hK0 e; omega)
      (fun e => by have := frameAddr_inj hK0 e; omega),
      e0 _ (by omega) (by omega) (by omega), hf3]
  have f30₃ : c₃.mem (frameAddr K 3 0) = (k + 1 : ℕ) := by rw [m₃]; exact b30
  have f31₃ : c₃.mem (frameAddr K 3 1) = 1 := by rw [m₃]; exact b31
  -- stage 4: pcopy
  have hsrc : ∀ j, frameAddr K 2 2 + j * K = frameAddr K 2 (2 + j) := fun j => frameAddr_add_mul K 2 2 j
  have hdst : ∀ j, frameAddr K 3 2 + j * K = frameAddr K 3 (2 + j) := fun j => frameAddr_add_mul K 3 2 j
  have hP : Spec ω pcopy (fun c => c = c₃)
      (fun _ c' => (∀ i < k, c'.mem (frameAddr K 3 2 + i * K) = c₃.mem (frameAddr K 2 2 + i * K)) ∧
        (∀ a, a ≠ 11 → a ≠ 12 → a ≠ 13 → a ≠ 14 → (∀ i < k, a ≠ frameAddr K 3 2 + i * K) →
          c'.mem a = c₃.mem a) ∧ c'.coins = c₃.coins ∧
        c'.cost ≤ c₃.cost + k * (pcopyC K (frameAddr K 2 2) K (frameAddr K 3 2) k + loopCost 14 4 k) +
          ∑ j ∈ Finset.range k, 2 * wordLen (c₃.mem (frameAddr K 2 2 + j * K)) + (adrLen 14 + 3)) :=
    (spec_pcopy ω K (frameAddr K 2 2) K (frameAddr K 3 2) k (by omega) (by have := hF 3 2; omega)
      (fun i _ => by have := hF 2 2; exact ⟨by omega, by omega, by omega, by omega⟩)
      (fun i _ i' _ => by
        rw [hsrc, hdst]; exact frameAddr_ne_frame (by omega) (by omega) (by decide))).conseq
      (fun c _ hc => by
        rw [hc, m₃, b12, b11, b15, b14]
        exact ⟨by rw [← m₃, k₃ 0 (by omega), h0], by rw [← m₃, k₃ 4 (by omega), h4], rfl, rfl, rfl, rfl⟩)
      (fun c c' _ _ hc h => by rw [hc] at h; exact h)
  refine spec_seq' st3 (spec_seq' hP (Spec.of_forall fun c₄ _ ⟨hcp, hkp, co₄, cost₄⟩ => ?_))
  have nd : ∀ x, x < K → ∀ i < k, x ≠ frameAddr K 3 2 + i * K := fun x hx i _ => by
    have := hF 3 (2 + i); rw [hdst]; omega
  have k₄ : ∀ x, x < 11 → c₄.mem x = c₀.mem x := fun x hx => by
    rw [hkp x (by omega) (by omega) (by omega) (by omega) (nd x (by omega)), k₃ x hx]
  have f3₄ : ∀ i, c₄.mem (frameAddr K 3 i) =
      if i = 0 then ((k + 1 : ℕ) : ℤ) else if i = 1 then 1 else if i < k + 2 then qm i else 0 := by
    intro i
    have := hF 3 i
    rcases Nat.lt_or_ge i 2 with hi | hi
    · rw [hkp _ (by omega) (by omega) (by omega) (by omega) (fun j _ => by
        rw [hdst]; intro e; have := frameAddr_inj hK0 e; omega)]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp [f30₃]
      · simp [f31₃]
    · rcases Nat.lt_or_ge i (k + 2) with hi' | hi'
      · have := hcp (i - 2) (by omega)
        rw [hdst, hsrc, show 2 + (i - 2) = i by omega, f2₃] at this
        rw [this, if_neg (by omega), if_neg (by omega), if_pos hi']
      · rw [hkp _ (by omega) (by omega) (by omega) (by omega) (fun j _ => by
          rw [hdst]; intro e; have := frameAddr_inj hK0 e; omega), f3₃ i hi,
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  -- stage 5: eA
  obtain ⟨e0', e20, e21, ekept, eco, ecost⟩ := eA_exec ω c₄ K
    (by rw [k₄ 0 (by omega), h0]) (by rw [k₄ 4 (by omega), h4]) hK
  obtain ⟨c₅, hc₅⟩ : ∃ c₅ : Config, c₅ = { execs eA ω c₄ with pc := 0 } := ⟨_, rfl⟩
  have m₅ : c₅.mem = (execs eA ω c₄).mem := by rw [hc₅]
  have st5 : Spec ω (S1 eA) (fun c => c = c₄) (fun _ c' => c' = c₅) :=
    spec_straight' eA (by simp [eA, Instr.NonJump]) (fun c hc => by rw [hc, hc₅])
  have f3₅ : ∀ i, c₅.mem (frameAddr K 3 i) =
      if i = 0 then ((k + 1 : ℕ) : ℤ) else if i = 1 then 1 else if i < k + 2 then qm i else 0 := by
    intro i; have := hF 3 i
    rw [m₅, ekept _ (by omega) (by omega) (by omega)
      (frameAddr_ne_frame (by omega) (by omega) (by decide))
      (frameAddr_ne_frame (by omega) (by omega) (by decide)), f3₄]
  have c4_1 : c₄.mem 1 = n := by rw [k₄ 1 (by omega), h1]
  have hWv : ∀ i < n + 10, wordLen (c₅.mem (frameAddr K 3 i)) ≤ Wq + D + 2 := by
    intro i _
    rw [f3₅]
    split_ifs with h0' h1' h2'
    · have := hDK (k + 1) (by omega); omega
    · simp
    · have := hWq i (by omega); omega
    · simp
  refine spec_seq' st5 ((spec_epi' ω K n (k + 1) (Wq + D + 2) hK hnK (by omega)).conseq
    (fun c _ hc => by
      rw [hc, m₅]
      refine ⟨e0', by rw [e20, c4_1], e21, ?_, ?_⟩
      · rw [← m₅, f3₅]; simp
      · intro i hi; rw [← m₅]; exact hWv i hi) ?_)
  rintro c c' _ _ hc ⟨hout', hco', hcost'⟩
  rw [hc] at hout' hco' hcost'
  refine ⟨?_, ?_, ?_⟩
  · rw [hout', List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [f3₅, if_neg (by omega), if_pos rfl]
    congr 1
    apply List.ext_getElem
    · simp [hk, hlen]
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      simp only [List.length_map, List.length_range] at hj1
      rw [f3₅, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [List.getElem_take, List.getElem_drop]
      have := hcell (1 + j) (by omega)
      rw [show j + 1 + 1 = 1 + j + 1 by omega, this]
  · rw [hco', hc₅]; show (execs eA ω c₄).coins = _; rw [eco, co₄, co₃, co₂, co₁]
  · have c5c : c₅.cost ≤ c₄.cost + 300 + 30 * D + D := by
      have : c₅.cost = (execs eA ω c₄).cost := by rw [hc₅]
      rw [this]; rw [c4_1, ← hD] at ecost; omega
    have hpc : pcopyC K (frameAddr K 2 2) K (frameAddr K 3 2) k + loopCost 14 4 k ≤ 141 + 13 * D := by
      unfold pcopyC loopCost
      rw [hsrc, hdst]
      have w1 := wl_frame_le K 2 (2 + k) (by omega)
      have w2 := wl_frame_le K 3 (2 + k) (by omega)
      have := hDK (2 + k + 2) (by omega)
      have := hDK k (by omega)
      have := a6 (d := 14) (by norm_num); have := a6 (d := 4) (by norm_num)
      rw [← hD] at w1 w2 ⊢
      omega
    have hsum : ∑ j ∈ Finset.range k, 2 * wordLen (c₃.mem (frameAddr K 2 2 + j * K)) ≤ k * (2 * Wq) := by
      have : ∀ j ∈ Finset.range k, 2 * wordLen (c₃.mem (frameAddr K 2 2 + j * K)) ≤ 2 * Wq := by
        intro j _; rw [hsrc, f2₃]; have := hWq (2 + j) (by omega); omega
      have := Finset.sum_le_sum this
      simpa [Finset.sum_const, Finset.card_range] using this
    have a14 := a6 (d := 14) (by norm_num)
    have m1 := Nat.mul_le_mul_left k hpc
    have m2 : k * (141 + 13 * D) ≤ n * (141 + 13 * D) := Nat.mul_le_mul_right _ hkn
    have m3 : k * (2 * Wq) ≤ n * (2 * Wq) := Nat.mul_le_mul_right _ hkn
    have m4 : n * (20 * D + 2 * (Wq + D + 2) + 400) + n * (141 + 13 * D) + n * (2 * Wq) ≤
        n * (600 + 40 * D + 4 * Wq) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    rw [← hD] at hcost'
    unfold outCost
    omega

theorem spec_false (ω : ℕ → Bool) (B : Block) (post : Config → Config → Prop) :
    Spec ω B (fun _ => False) post := fun _ _ _ _ _ h => h.elim

theorem spec_ite_pos {ω : ℕ → Bool} {r : ℕ} {B₁ B₂ : Block} {c₀ : Config} {Q : Config → Prop}
    (hr : 0 < c₀.mem r)
    (h : Spec ω B₁ (fun c => c = c₀.tick (testCost r c₀)) (fun _ c' => Q c')) :
    Spec ω (Block.ite r B₁ B₂) (fun c => c = c₀) (fun _ c' => Q c') := by
  refine (spec_ite (pre := fun c => c = c₀) h (spec_false ω B₂ (fun _ c' => Q c'))
    (fun c _ hc _ => by rw [hc]) (fun c _ hc h' => by rw [hc] at h'; exact absurd hr (not_lt.2 h'))).conseq
    (fun _ _ h => h) ?_
  rintro c c' _ _ rfl (⟨_, h⟩ | ⟨h', _⟩)
  · exact h
  · exact absurd hr (not_lt.2 h')

theorem spec_ite_neg {ω : ℕ → Bool} {r : ℕ} {B₁ B₂ : Block} {c₀ : Config} {Q : Config → Prop}
    (hr : c₀.mem r ≤ 0)
    (h : Spec ω B₂ (fun c => c = c₀.tick (testCost r c₀)) (fun _ c' => Q (c'.tick 1))) :
    Spec ω (Block.ite r B₁ B₂) (fun c => c = c₀) (fun _ c' => Q c') := by
  refine (spec_ite (pre := fun c => c = c₀) (spec_false ω B₁ (fun _ c' => Q c')) h
    (fun c _ hc h' => by rw [hc] at h'; exact absurd h' (not_lt.2 hr)) (fun c _ hc _ => by rw [hc])).conseq
    (fun _ _ h => h) ?_
  rintro c c' _ _ rfl (⟨h', _⟩ | ⟨_, c₂, _, h, rfl⟩)
  · exact absurd h' (not_lt.2 hr)
  · exact h

theorem spec_NOSOL_at (ω : ℕ → Bool) (c₀ : Config) (B : ℕ) (hB : c₀.cost + 31 ≤ B) :
    Spec ω NOSOL (fun c => c = c₀)
      (fun _ c' => outputOf (c'.tick 1) = noSolutionWords ∧ (c'.tick 1).coins = c₀.coins ∧
        (c'.tick 1).cost ≤ B) :=
  (spec_NOSOL ω).conseq (fun _ _ _ => trivial) (fun c c' _ _ hc ⟨h1, h2, h3⟩ => by
    rw [hc] at h2 h3
    refine ⟨by simpa [outputOf] using h1, by simpa using h2, by simp; omega⟩)

def HP : Block := (S1 ldQ1).seq (Block.ite 22 NOSOL (Block.ite 23 NOSOL OUT))
def HEAD : Block := (S1 ldQ0).seq (Block.ite 16 HP NOSOL)

def headCost (n D W0 Wq : ℕ) : ℕ := 300 + 6 * D + 2 * W0 + 6 * Wq + outCost n D W0 Wq

theorem spec_HEAD (ω : ℕ → Bool) (K n : ℕ) (qm : ℕ → ℤ) (oQ : List ℤ)
    (hout : outputOf ⟨0, qm, 0, 0⟩ = oQ) (W0 Wq : ℕ)
    (hW0 : wordLen (qm 0) ≤ W0) (hWq : ∀ a, 1 ≤ a → wordLen (qm a) ≤ Wq)
    (hK : 32 ≤ K) (hnK : n + 13 ≤ K) (c₀ : Config) (h0 : c₀.mem 0 = K) (h4 : c₀.mem 4 = 1)
    (h1 : c₀.mem 1 = n)
    (hf2 : ∀ i, c₀.mem (frameAddr K 2 i) = qm i) (hf3 : ∀ i, c₀.mem (frameAddr K 3 i) = 0) :
    Spec ω HEAD (fun c => c = c₀)
      (fun _ c' => outputOf c' = (if oQ.head? = some 1 then 1 :: (oQ.drop 1).take n
          else noSolutionWords) ∧ c'.coins = c₀.coins ∧
        c'.cost ≤ c₀.cost + headCost n (wordLen (K : ℤ)) W0 Wq) := by
  obtain ⟨hl, hcell⟩ := outputOf_cells hout
  have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
  have a16 := a6 (d := 16) (by norm_num); have a22 := a6 (d := 22) (by norm_num)
  have a23 := a6 (d := 23) (by norm_num)
  have hO := outCost n (wordLen (K : ℤ)) W0 Wq
  obtain ⟨q0, l0, k0, co0, cost0⟩ := ldQ0_exec ω c₀ K h0 hK
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Config, c₁ = { execs ldQ0 ω c₀ with pc := 0 } := ⟨_, rfl⟩
  have m₁ : c₁.mem = (execs ldQ0 ω c₀).mem := by rw [hc₁]
  have st1 : Spec ω (S1 ldQ0) (fun c => c = c₀) (fun _ c' => c' = c₁) :=
    spec_straight' ldQ0 (by simp [ldQ0, Instr.NonJump]) (fun c hc => by rw [hc, hc₁])
  have cost₁ : c₁.cost ≤ c₀.cost + 60 + 2 * wordLen (K : ℤ) + W0 := by
    have : c₁.cost = (execs ldQ0 ω c₀).cost := by rw [hc₁]
    rw [this]; rw [hf2] at cost0; omega
  have co₁ : c₁.coins = c₀.coins := by rw [hc₁]; exact co0
  have c16 : c₁.mem 16 = qm 0 := by rw [m₁, q0, hf2]
  refine spec_seq' st1 ?_
  rcases lt_or_ge 0 (qm 0) with hpos | hneg
  · -- nonempty output
    refine spec_ite_pos (by rw [c16]; exact hpos) ?_
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Config, c₂ = c₁.tick (testCost 16 c₁) := ⟨_, rfl⟩
    rw [← hc₂]
    have m₂ : c₂.mem = c₁.mem := by rw [hc₂]; rfl
    have cost₂ : c₂.cost ≤ c₁.cost + 7 + W0 := by
      rw [hc₂]; simp only [Config.tick_cost, testCost]; rw [c16]; omega
    have k₂ : ∀ x, x ≠ 16 → x ≠ 20 → x ≠ 26 → c₂.mem x = c₀.mem x := fun x a b d => by
      rw [m₂, m₁, k0 x a b d]
    obtain ⟨q22, q23, k3, co3, cost3⟩ := ldQ1_exec ω c₂ K (by rw [k₂ 0 (by decide) (by decide) (by decide), h0])
      (by rw [k₂ 4 (by decide) (by decide) (by decide), h4]) (by rw [m₂, m₁, l0]) hK
    obtain ⟨c₃, hc₃⟩ : ∃ c₃ : Config, c₃ = { execs ldQ1 ω c₂ with pc := 0 } := ⟨_, rfl⟩
    have m₃ : c₃.mem = (execs ldQ1 ω c₂).mem := by rw [hc₃]
    have st3 : Spec ω (S1 ldQ1) (fun c => c = c₂) (fun _ c' => c' = c₃) :=
      spec_straight' ldQ1 (by simp [ldQ1, Instr.NonJump]) (fun c hc => by rw [hc, hc₃])
    have f21 : c₂.mem (frameAddr K 2 1) = qm 1 := by
      have := hF 2 1; rw [k₂ _ (by omega) (by omega) (by omega), hf2]
    have cost₃ : c₃.cost ≤ c₂.cost + 100 + 4 * wordLen (K : ℤ) + 4 * Wq := by
      have : c₃.cost = (execs ldQ1 ω c₂).cost := by rw [hc₃]
      have hw1 := hWq 1 le_rfl
      rw [this]; rw [f21] at cost3; omega
    have co₃ : c₃.coins = c₀.coins := by
      rw [hc₃]; show (execs ldQ1 ω c₂).coins = _; rw [co3, hc₂]; simp [co₁]
    have k₃ : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 26 →
        c₃.mem x = c₀.mem x := fun x a b d e f g h => by rw [m₃, k3 x b d e f g, k₂ x a d h]
    have c22 : c₃.mem 22 = qm 1 - 1 := by rw [m₃, q22, f21]
    have c23 : c₃.mem 23 = 1 - qm 1 := by rw [m₃, q23, f21]
    have hne : oQ ≠ [] := by
      intro e; rw [e] at hl; simp at hl; omega
    have hhead : oQ.head? = some (qm 1) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
        rcases oQ with _ | _ <;> simp_all), hcell 0 (by rcases oQ with _ | _ <;> simp_all)]
    have w1 : wordLen (qm 1 - 1) ≤ Wq + 2 := by
      have := wordLen_sub_le (qm 1) 1; have := hWq 1 le_rfl; simp only [wordLen_one] at *; omega
    have w2 : wordLen (1 - qm 1) ≤ Wq + 2 := by
      have := wordLen_sub_le 1 (qm 1); have := hWq 1 le_rfl; simp only [wordLen_one] at *; omega
    refine spec_seq' st3 ?_
    unfold headCost
    rcases lt_or_ge 0 (qm 1 - 1) with hg | hg
    · refine spec_ite_pos (by rw [c22]; exact hg) ?_
      refine (spec_NOSOL_at ω _ _ le_rfl).conseq (fun _ _ h => h) ?_
      rintro c c' _ _ _ ⟨o1, o2, o3⟩
      refine ⟨by rw [if_neg (by rw [hhead]; simp; omega)] at *; simpa [outputOf] using o1,
        by simpa [co₃] using o2, ?_⟩
      simp only [Config.tick_cost, testCost] at o3 ⊢; rw [c22] at o3; omega
    · refine spec_ite_neg (by rw [c22]; exact hg) ?_
      rcases lt_or_ge 0 (1 - qm 1) with hg' | hg'
      · refine spec_ite_pos (by simp [c23]; omega) ?_
        refine (spec_NOSOL_at ω _ _ le_rfl).conseq (fun _ _ h => h) ?_
        rintro c c' _ _ _ ⟨o1, o2, o3⟩
        refine ⟨by rw [if_neg (by rw [hhead]; simp; omega)]; simpa [outputOf] using o1,
          by simpa [co₃] using o2, ?_⟩
        simp only [Config.tick_cost, testCost, Config.tick_mem] at o3 ⊢; rw [c22, c23] at o3; omega
      · have hq1 : qm 1 = 1 := by omega
        refine spec_ite_neg (by simp [c23]; omega) ?_
        have hOUT := spec_OUT ω K n qm oQ hout hpos W0 Wq hW0 hWq hK hnK
          ((c₃.tick (testCost 22 c₃)).tick (testCost 23 (c₃.tick (testCost 22 c₃))))
          (by simp [k₃ 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0])
          (by simp [k₃ 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4])
          (by simp [k₃ 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1])
          (by simp [m₃, k3 16 (by decide) (by decide) (by decide) (by decide) (by decide), m₂, c16])
          (fun i => by
            have := hF 2 i
            simp [k₃ (frameAddr K 2 i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf2])
          (fun i => by
            have := hF 3 i
            simp [k₃ (frameAddr K 3 i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf3])
        refine hOUT.conseq (fun _ _ h => h) ?_
        rintro c c' _ _ _ ⟨o1, o2, o3⟩
        refine ⟨by rw [if_pos (by rw [hhead, hq1])]; simpa [outputOf] using o1,
          by simpa [co₃] using o2, ?_⟩
        simp only [Config.tick_cost, testCost, Config.tick_mem] at o3 ⊢; rw [c22, c23] at o3; omega
  · refine spec_ite_neg (by rw [c16]; exact hneg) ?_
    have hnil : oQ = [] := by
      apply List.eq_nil_of_length_eq_zero; omega
    refine (spec_NOSOL_at ω _ _ le_rfl).conseq (fun _ _ h => h) ?_
    rintro c c' _ _ _ ⟨o1, o2, o3⟩
    refine ⟨by rw [hnil]; simpa [outputOf] using o1, by simpa [co₁] using o2, ?_⟩
    simp only [Config.tick_cost, testCost] at o3 ⊢; rw [c16] at o3; unfold headCost; omega

end PIPE
end SubsetSumPartialMatch.SubsetSum


/-! PIPE part G: calling Q and the continuation block (copy oE, call Q, head test, output). -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def CALLQ (Q : Program) : Block := (S1 (setJ 2)).seq (simBlock simR Q)

theorem CALLQ_noRand (Q : Program) : (CALLQ Q).NoRand :=
  (Block.noRand_straight (by simp [setJ])).seq (simBlock_noRand _ _)

theorem spec_CALLQ (ω : ℕ → Bool) (Q : Program) (hQ : Deterministic Q) (oE oQ : List ℤ) (NQ : ℕ)
    (ho : Outputs Q blankTape oE oQ) (hc : CostWithin Q blankTape oE NQ) (K : ℕ) (hK : 32 ≤ K)
    (c₀ : Config) (h0 : c₀.mem 0 = K) (hf2 : ∀ i, c₀.mem (frameAddr K 2 i) = initMem oE i) :
    Spec ω (CALLQ Q) (fun c => c = c₀)
      (fun _ c' => c'.coins = c₀.coins ∧
        (∃ qm : ℕ → ℤ, (∀ i, c'.mem (frameAddr K 2 i) = qm i) ∧ outputOf ⟨0, qm, 0, 0⟩ = oQ ∧
          ∀ a, wordLen (qm a) ≤ wordLen (initMem oE a) + NQ) ∧
        (∀ a, (a < 5 ∨ 11 ≤ a) → (∀ i, a ≠ frameAddr K 2 i) → c'.mem a = c₀.mem a) ∧
        c'.cost ≤ c₀.cost + 10 + 200 * (wordLen (K : ℤ) + 25) * NQ) := by
  have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Config, c₁ = { execs (setJ 2) ω c₀ with pc := 0 } := ⟨_, rfl⟩
  have hm : ∀ x, x ≠ 5 → c₁.mem x = c₀.mem x := fun x hx => by
    rw [hc₁]; simp [setJ, execs, exec, Config.write, Function.update_of_ne hx]
  have h5 : c₁.mem 5 = 2 := by rw [hc₁]; simp [setJ, execs, exec, Config.write]
  have co₁ : c₁.coins = c₀.coins := by rw [hc₁]; simp [setJ, execs, exec, Config.write]
  have cost₁ : c₁.cost ≤ c₀.cost + 10 := by
    rw [hc₁]; simp only [setJ, execs, exec, Config.write]
    have : adrLen 5 ≤ 6 := adrLen_le_6 (by norm_num)
    rw [show wordLen ((2 : ℕ) : ℤ) = 3 by decide]
    omega
  have st1 : Spec ω (S1 (setJ 2)) (fun c => c = c₀) (fun _ c' => c' = c₁) :=
    spec_straight' (setJ 2) (by simp [setJ, Instr.NonJump]) (fun c hc => by rw [hc, hc₁])
  refine spec_seq' st1 ?_
  refine (spec_callN (j := 2) (simR_OK hK) ω hQ ho hc).conseq ?_ ?_
  · rintro c _ rfl
    refine ⟨by simpa [simR, hm 0 (by decide)] using h0, by simpa [simR] using h5, fun i => ?_⟩
    rw [hm _ (by have := hF 2 i; omega), hf2]
  rintro c c' _ _ rfl ⟨hco', ⟨qm, ⟨hag1, hag2⟩, hout, hwl⟩, hcost'⟩
  refine ⟨hco'.trans co₁, ⟨qm, hag1, hout, hwl⟩, fun a ha hfa => ?_, ?_⟩
  · rw [hag2 a (by unfold SimRegs.NotScr simR; simp only; omega) hfa, hm a (by omega)]
  · have hW := simR_W_le K 2 (by norm_num)
    have : 200 * simR.W K 2 * NQ ≤ 200 * (wordLen (K : ℤ) + 25) * NQ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)
    omega

def CONT (Q : Program) : Block := COPYE.seq ((CALLQ Q).seq HEAD)

theorem epiCode_noRand : (epiCode 20 21).NoRand := by
  have hsub : ∀ k d, Instr.rand d ∉ subsFrom k := by
    intro k; induction k with
    | zero => simp [subsFrom]
    | succ k ih => intro d; simp [subsFrom, ih]
  have hlds : ∀ k d, Instr.rand d ∉ loadsUpTo k := by
    intro k; induction k with
    | zero => simp [loadsUpTo]
    | succ k ih => intro d; simp [loadsUpTo, ih]
  unfold epiCode
  refine (Block.noRand_straight ?_).seq ((Block.NoRand.forDown (Block.noRand_straight ?_)).seq
    (Block.noRand_straight ?_))
  · intro d; simp [ldR, regAddr, epiSetup2]
  · intro d; simp [epiBody]
  · intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (h | h) | h
    · simp [tailA1] at h
    · exact hsub 9 d h
    · exact hlds 10 d h

theorem OUT_noRand : OUT.NoRand :=
  (Block.noRand_straight (by simp [kA])).seq
    (((Block.noRand_straight (by simp [kB1])).ite (Block.noRand_straight (by simp [kB2]))).seq
    ((Block.noRand_straight (by simp [bA])).seq (pcopy_noRand.seq
    ((Block.noRand_straight (by simp [eA])).seq epiCode_noRand))))

theorem HEAD_noRand : HEAD.NoRand :=
  (Block.noRand_straight (by simp [ldQ0])).seq
    (((Block.noRand_straight (by simp [ldQ1])).seq (NOSOL_noRand.ite (NOSOL_noRand.ite OUT_noRand))).ite
      NOSOL_noRand)

theorem CONT_noRand (Q : Program) : (CONT Q).NoRand :=
  COPYE_noRand.seq ((CALLQ_noRand Q).seq HEAD_noRand)

def contCost (m Λ WoE W0E D NQ n : ℕ) : ℕ :=
  copyCost m Λ WoE W0E + 10 + 200 * (D + 25) * NQ + headCost n D (Λ + NQ) (WoE + 1 + NQ)

theorem spec_CONT (ω : ℕ → Bool) (Q : Program) (hQ : Deterministic Q) (K : ℕ) (hK : 32 ≤ K)
    (n : ℕ) (hnK : n + 13 ≤ K) (qmE : ℕ → ℤ) (oE : List ℤ) (hout : outputOf ⟨0, qmE, 0, 0⟩ = oE)
    (Λ W0E : ℕ) (hΛ : wordLen (K : ℤ) + wordLen ((oE.length + 3 : ℕ) : ℤ) ≤ Λ)
    (hW0E : wordLen (qmE 0) ≤ W0E) (oQ : List ℤ) (NQ : ℕ)
    (ho : Outputs Q blankTape oE oQ) (hc : CostWithin Q blankTape oE NQ)
    (c₀ : Config) (h0 : c₀.mem 0 = K) (h4 : c₀.mem 4 = 1) (h1 : c₀.mem 1 = n)
    (h16 : c₀.mem 16 = qmE 0) (hf1 : ∀ i, c₀.mem (frameAddr K 1 i) = qmE i)
    (hf2 : ∀ i, c₀.mem (frameAddr K 2 i) = 0) (hf3 : ∀ i, c₀.mem (frameAddr K 3 i) = 0) :
    Spec ω (CONT Q) (fun c => c = c₀)
      (fun _ c' => outputOf c' = (if oQ.head? = some 1 then 1 :: (oQ.drop 1).take n
          else noSolutionWords) ∧ c'.coins = c₀.coins ∧
        c'.cost ≤ c₀.cost + contCost oE.length Λ (wordsLen oE) W0E (wordLen (K : ℤ)) NQ n) := by
  have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
  refine spec_seq' (spec_COPYE ω K hK qmE oE hout Λ W0E hΛ hW0E c₀ h0 h4 h16 hf1 hf2)
    (Spec.of_forall fun c₁ _ ⟨hf2', hk1, co1, cost1⟩ => ?_)
  have k1 : ∀ x, x < 11 → c₁.mem x = c₀.mem x := fun x hx =>
    hk1 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i => by have := hF 2 i; omega)
  refine spec_seq' (spec_CALLQ ω Q hQ oE oQ NQ ho hc K hK c₁ (by rw [k1 0 (by omega), h0]) hf2')
    (Spec.of_forall fun c₂ _ ⟨co2, ⟨qmQ, hq2, houtQ, hwlQ⟩, hk2, cost2⟩ => ?_)
  have k2 : ∀ x, x < 5 → c₂.mem x = c₀.mem x := fun x hx => by
    rw [hk2 x (Or.inl hx) (fun i => by have := hF 2 i; omega), k1 x (by omega)]
  have hW0 : wordLen (qmQ 0) ≤ Λ + NQ := by
    have := hwlQ 0
    have h2 : wordLen ((oE.length : ℕ) : ℤ) ≤ wordLen ((oE.length + 3 : ℕ) : ℤ) := wl_nat_le (by omega)
    simp only [initMem] at this
    omega
  have hWq : ∀ a, 1 ≤ a → wordLen (qmQ a) ≤ wordsLen oE + 1 + NQ := fun a ha => by
    have := hwlQ a; have := wordLen_initMem_le oE a ha; omega
  refine (spec_HEAD ω K n qmQ oQ houtQ (Λ + NQ) (wordsLen oE + 1 + NQ) hW0 hWq hK hnK c₂
    (by rw [k2 0 (by omega), h0]) (by rw [k2 4 (by omega), h4]) (by rw [k2 1 (by omega), h1]) hq2
    (fun i => by
      have := hF 3 i
      rw [hk2 _ (Or.inr (by omega)) (fun i' => frameAddr_ne_frame (by omega) (by omega) (by decide)),
        hk1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun i' => frameAddr_ne_frame (by omega) (by omega) (by decide)), hf3])).conseq
    (fun _ _ h => h) ?_
  rintro c c' _ _ _ ⟨o1, o2, o3⟩
  refine ⟨o1, by rw [o2, co2, co1], ?_⟩
  unfold contCost
  omega

end PIPE
end SubsetSumPartialMatch.SubsetSum


/-! PIPE part H: the decision on E's output (abort test) and the middle block. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

@[simp] theorem outputOf_tick (c : Config) (k : ℕ) : outputOf (c.tick k) = outputOf c := rfl

def ldE0 : List Instr := [.add 20 0 4, .load 16 20, .sub 18 16 4, .const 21 1, .sub 19 21 16]

theorem ldE0_exec (ω : ℕ → Bool) (c : Config) (K : ℕ) (h0 : c.mem 0 = K) (h4 : c.mem 4 = 1)
    (hK : 32 ≤ K) :
    (execs ldE0 ω c).mem 16 = c.mem (frameAddr K 1 0) ∧
    (execs ldE0 ω c).mem 18 = c.mem (frameAddr K 1 0) - 1 ∧
    (execs ldE0 ω c).mem 19 = 1 - c.mem (frameAddr K 1 0) ∧
    (execs ldE0 ω c).mem 20 = frameAddr K 1 0 ∧
    (∀ x, x ≠ 16 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → (execs ldE0 ω c).mem x = c.mem x) ∧
    (execs ldE0 ω c).coins = c.coins ∧
    (execs ldE0 ω c).cost ≤ c.cost + 100 + 4 * wordLen (K : ℤ) +
      6 * wordLen (c.mem (frameAddr K 1 0)) := by
  have hf : frameAddr K 1 0 = K + 1 := by unfold frameAddr; ring
  have e : ((K : ℤ) + 1).natAbs = K + 1 := by omega
  rw [hf]
  simp (config := { decide := true }) only [ldE0, execs_cons, execs_nil, exec, Config.write,
    Function.update_apply, h0, h4, e, if_true, if_false]
  have n1 : K + 1 ≠ 20 := by omega
  simp only [n1, if_false]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d e f => by simp [a, b, d, e, f],
    trivial, ?_⟩
  have := wordLen_add_le (K : ℤ) 1
  have := wordLen_sub_le (c.mem (K + 1)) 1
  have := wordLen_sub_le 1 (c.mem (K + 1))
  have := a6 (d := 16) (by norm_num); have := a6 (d := 20) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 21) (by norm_num); have := a6 (d := 18) (by norm_num)
  have := a6 (d := 19) (by norm_num)
  simp only [wordLen_one] at *
  push_cast at *
  omega

def ldE1 : List Instr := [.add 20 20 0, .load 17 20, .add 22 17 4, .const 21 (-1), .sub 23 21 17]

theorem ldE1_exec (ω : ℕ → Bool) (c : Config) (K : ℕ) (h0 : c.mem 0 = K) (h4 : c.mem 4 = 1)
    (h20 : c.mem 20 = frameAddr K 1 0) (hK : 32 ≤ K) :
    (execs ldE1 ω c).mem 22 = c.mem (frameAddr K 1 1) + 1 ∧
    (execs ldE1 ω c).mem 23 = -1 - c.mem (frameAddr K 1 1) ∧
    (∀ x, x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → (execs ldE1 ω c).mem x = c.mem x) ∧
    (execs ldE1 ω c).coins = c.coins ∧
    (execs ldE1 ω c).cost ≤ c.cost + 120 + 6 * wordLen (K : ℤ) +
      6 * wordLen (c.mem (frameAddr K 1 1)) := by
  have hf : frameAddr K 1 1 = (K + 1) + K := by unfold frameAddr; ring
  have hf0 : frameAddr K 1 0 = K + 1 := by unfold frameAddr; ring
  rw [hf0] at h20
  have e : ((((K + 1 : ℕ) : ℤ)) + K).natAbs = K + 1 + K := by omega
  rw [hf]
  simp (config := { decide := true }) only [ldE1, execs_cons, execs_nil, exec, Config.write,
    Function.update_apply, h0, h4, h20, e, if_true, if_false]
  have n1 : K + 1 + K ≠ 20 := by omega
  simp only [n1, if_false]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d e f => by simp [a, b, d, e, f], trivial, ?_⟩
  have := wordLen_add_le ((K + 1 : ℕ) : ℤ) (K : ℤ)
  have : wordLen ((K + 1 : ℕ) : ℤ) ≤ wordLen (K : ℤ) + 2 := by
    have := wordLen_add_le (K : ℤ) 1; push_cast; simp only [wordLen_one] at this; omega
  have := wordLen_add_le (c.mem (K + 1 + K)) 1
  have := wordLen_sub_le (-1) (c.mem (K + 1 + K))
  have hm1 : wordLen (-1 : ℤ) = 2 := by simp [wordLen]
  have := a6 (d := 17) (by norm_num); have := a6 (d := 20) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 21) (by norm_num); have := a6 (d := 22) (by norm_num)
  have := a6 (d := 23) (by norm_num)
  simp only [wordLen_one, hm1] at *
  push_cast at *
  omega

def CHK1 (Q : Program) : Block := (S1 ldE1).seq (Block.ite 22 (CONT Q) (Block.ite 23 (CONT Q) NOSOL))
def MID (Q : Program) : Block :=
  (S1 ldE0).seq (Block.ite 18 (CONT Q) (Block.ite 19 (CONT Q) (CHK1 Q)))

theorem MID_noRand (Q : Program) : (MID Q).NoRand :=
  (Block.noRand_straight (by simp [ldE0])).seq ((CONT_noRand Q).ite ((CONT_noRand Q).ite
    ((Block.noRand_straight (by simp [ldE1])).seq ((CONT_noRand Q).ite ((CONT_noRand Q).ite
      NOSOL_noRand)))))

def midOver (D W0 W1 : ℕ) : ℕ := 400 + 10 * D + 10 * W0 + 10 * W1

/-- The state on which the middle block runs. -/
def MGood (K n : ℕ) (qmE : ℕ → ℤ) (c : Config) : Prop :=
  c.mem 0 = K ∧ c.mem 4 = 1 ∧ c.mem 1 = n ∧ (∀ i, c.mem (frameAddr K 1 i) = qmE i) ∧
    (∀ i, c.mem (frameAddr K 2 i) = 0) ∧ (∀ i, c.mem (frameAddr K 3 i) = 0)

theorem MGood_tick {K n : ℕ} {qmE : ℕ → ℤ} {c : Config} (h : MGood K n qmE c) (k : ℕ) :
    MGood K n qmE (c.tick k) := h

theorem MGood_kept {K n : ℕ} {qmE : ℕ → ℤ} {c c' : Config} (hK : 32 ≤ K) (h : MGood K n qmE c)
    (hk : ∀ x, x < 5 ∨ K ≤ x → c'.mem x = c.mem x) : MGood K n qmE c' := by
  obtain ⟨a, b, d, e, f, g⟩ := h
  have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
  exact ⟨by rw [hk 0 (by omega), a], by rw [hk 4 (by omega), b], by rw [hk 1 (by omega), d],
    fun i => by rw [hk _ (Or.inr (hF 1 i)), e], fun i => by rw [hk _ (Or.inr (hF 2 i)), f],
    fun i => by rw [hk _ (Or.inr (hF 3 i)), g]⟩

theorem spec_MID_gen (ω : ℕ → Bool) (Q : Program) (K n : ℕ) (hK : 32 ≤ K) (qmE : ℕ → ℤ)
    (W0 W1 : ℕ) (hW0 : wordLen (qmE 0) ≤ W0) (hW1 : wordLen (qmE 1) ≤ W1) (X : List ℤ) (CC : ℕ)
    (hC : ¬ (qmE 0 = 1 ∧ qmE 1 = -1) → ∀ c, MGood K n qmE c → c.mem 16 = qmE 0 →
      Spec ω (CONT Q) (fun c' => c' = c)
        (fun _ c' => outputOf c' = X ∧ c'.coins = c.coins ∧ c'.cost ≤ c.cost + CC))
    (hX : qmE 0 = 1 ∧ qmE 1 = -1 → X = noSolutionWords)
    (c₀ : Config) (hg : MGood K n qmE c₀) :
    Spec ω (MID Q) (fun c => c = c₀)
      (fun _ c' => outputOf c' = X ∧ c'.coins = c₀.coins ∧
        c'.cost ≤ c₀.cost + midOver (wordLen (K : ℤ)) W0 W1 + CC) := by
  have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
  obtain ⟨g0, g4, g1, g1f, g2f, g3f⟩ := hg
  have a18 := a6 (d := 18) (by norm_num); have a19 := a6 (d := 19) (by norm_num)
  have a22 := a6 (d := 22) (by norm_num); have a23 := a6 (d := 23) (by norm_num)
  obtain ⟨p16, p18, p19, p20, pk, pco, pcost⟩ := ldE0_exec ω c₀ K g0 g4 hK
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Config, c₁ = { execs ldE0 ω c₀ with pc := 0 } := ⟨_, rfl⟩
  have m₁ : c₁.mem = (execs ldE0 ω c₀).mem := by rw [hc₁]
  have st1 : Spec ω (S1 ldE0) (fun c => c = c₀) (fun _ c' => c' = c₁) :=
    spec_straight' ldE0 (by simp [ldE0, Instr.NonJump]) (fun c hc => by rw [hc, hc₁])
  have co₁ : c₁.coins = c₀.coins := by rw [hc₁]; exact pco
  have cost₁ : c₁.cost ≤ c₀.cost + 100 + 4 * wordLen (K : ℤ) + 6 * W0 := by
    have : c₁.cost = (execs ldE0 ω c₀).cost := by rw [hc₁]
    rw [this]; rw [g1f] at pcost; omega
  have G₁ : MGood K n qmE c₁ := MGood_kept hK ⟨g0, g4, g1, g1f, g2f, g3f⟩ (fun x hx => by
    rw [m₁]; exact pk x (by omega) (by omega) (by omega) (by omega) (by omega))
  have c16 : c₁.mem 16 = qmE 0 := by rw [m₁, p16, g1f]
  have c18 : c₁.mem 18 = qmE 0 - 1 := by rw [m₁, p18, g1f]
  have c19 : c₁.mem 19 = 1 - qmE 0 := by rw [m₁, p19, g1f]
  have c20 : c₁.mem 20 = frameAddr K 1 0 := by rw [m₁, p20]
  have w18 : wordLen (qmE 0 - 1) ≤ W0 + 2 := by
    have := wordLen_sub_le (qmE 0) 1; simp only [wordLen_one] at this; omega
  have w19 : wordLen (1 - qmE 0) ≤ W0 + 2 := by
    have := wordLen_sub_le 1 (qmE 0); simp only [wordLen_one] at this; omega
  -- a call of CONT from a good state reached from c₁ with a bounded extra cost
  have callC : ∀ (c : Config) (ex : ℕ), ¬ (qmE 0 = 1 ∧ qmE 1 = -1) → MGood K n qmE c →
      c.mem 16 = qmE 0 → c.coins = c₀.coins →
      c.cost + ex ≤ c₀.cost + midOver (wordLen (K : ℤ)) W0 W1 →
      Spec ω (CONT Q) (fun c' => c' = c)
        (fun _ c' => outputOf (c'.tick ex) = X ∧ (c'.tick ex).coins = c₀.coins ∧
          (c'.tick ex).cost ≤ c₀.cost + midOver (wordLen (K : ℤ)) W0 W1 + CC) := by
    intro c ex hna hgc h16 hco hcost
    refine (hC hna c hgc h16).conseq (fun _ _ h => h) ?_
    rintro _ c' _ _ _ ⟨o1, o2, o3⟩
    refine ⟨by simpa using o1, by simpa [hco] using o2, by simp; omega⟩
  have callC0 : ∀ (c : Config), ¬ (qmE 0 = 1 ∧ qmE 1 = -1) → MGood K n qmE c →
      c.mem 16 = qmE 0 → c.coins = c₀.coins →
      c.cost ≤ c₀.cost + midOver (wordLen (K : ℤ)) W0 W1 →
      Spec ω (CONT Q) (fun c' => c' = c)
        (fun _ c' => outputOf c' = X ∧ c'.coins = c₀.coins ∧
          c'.cost ≤ c₀.cost + midOver (wordLen (K : ℤ)) W0 W1 + CC) := by
    intro c hna hgc h16 hco hcost
    refine (callC c 0 hna hgc h16 hco (by omega)).conseq (fun _ _ h => h) ?_
    rintro _ c' _ _ _ ⟨o1, o2, o3⟩
    exact ⟨by simpa using o1, by simpa using o2, by simpa using o3⟩
  refine spec_seq' st1 ?_
  rcases lt_or_ge 0 (qmE 0 - 1) with hA | hA
  · refine spec_ite_pos (by rw [c18]; exact hA) ?_
    refine callC0 _ (fun h => by omega) (MGood_tick G₁ _) (by simp [c16]) (by simp [co₁]) ?_
    simp only [Config.tick_cost, testCost, c18]; unfold midOver; omega
  refine spec_ite_neg (by rw [c18]; exact hA) ?_
  rcases lt_or_ge 0 (1 - qmE 0) with hB | hB
  · refine spec_ite_pos (by simp [c19]; omega) ?_
    refine callC _ 1 (fun h => by omega) (MGood_tick (MGood_tick G₁ _) _) (by simp [c16])
      (by simp [co₁]) ?_
    simp only [Config.tick_cost, testCost, Config.tick_mem, c18, c19]; unfold midOver; omega
  refine spec_ite_neg (by simp [c19]; omega) ?_
  have hv : qmE 0 = 1 := by omega
  -- CHK1
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Config,
      c₂ = (c₁.tick (testCost 18 c₁)).tick (testCost 19 (c₁.tick (testCost 18 c₁))) := ⟨_, rfl⟩
  rw [← hc₂]
  have m₂ : c₂.mem = c₁.mem := by rw [hc₂]; rfl
  have co₂ : c₂.coins = c₀.coins := by rw [hc₂]; simp [co₁]
  have cost₂ : c₂.cost ≤ c₁.cost + 18 + 2 * W0 := by
    rw [hc₂]; simp only [Config.tick_cost, testCost, Config.tick_mem, c18, c19]; omega
  have G₂ : MGood K n qmE c₂ := by rw [hc₂]; exact MGood_tick (MGood_tick G₁ _) _
  obtain ⟨q22, q23, qk, qco, qcost⟩ := ldE1_exec ω c₂ K (by rw [m₂]; exact G₁.1)
    (by rw [m₂]; exact G₁.2.1) (by rw [m₂, c20]) hK
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : Config, c₃ = { execs ldE1 ω c₂ with pc := 0 } := ⟨_, rfl⟩
  have m₃ : c₃.mem = (execs ldE1 ω c₂).mem := by rw [hc₃]
  have st3 : Spec ω (S1 ldE1) (fun c => c = c₂) (fun _ c' => c' = c₃) :=
    spec_straight' ldE1 (by simp [ldE1, Instr.NonJump]) (fun c hc => by rw [hc, hc₃])
  have co₃ : c₃.coins = c₀.coins := by rw [hc₃]; show (execs ldE1 ω c₂).coins = _; rw [qco, co₂]
  have f11 : c₂.mem (frameAddr K 1 1) = qmE 1 := G₂.2.2.2.1 1
  have cost₃ : c₃.cost ≤ c₂.cost + 120 + 6 * wordLen (K : ℤ) + 6 * W1 := by
    have : c₃.cost = (execs ldE1 ω c₂).cost := by rw [hc₃]
    rw [this]; rw [f11] at qcost; omega
  have G₃ : MGood K n qmE c₃ := MGood_kept hK G₂ (fun x hx => by
    rw [m₃]; exact qk x (by omega) (by omega) (by omega) (by omega) (by omega))
  have c3_16 : c₃.mem 16 = qmE 0 := by
    rw [m₃, qk 16 (by decide) (by decide) (by decide) (by decide) (by decide), m₂, c16]
  have c22 : c₃.mem 22 = qmE 1 + 1 := by rw [m₃, q22, f11]
  have c23 : c₃.mem 23 = -1 - qmE 1 := by rw [m₃, q23, f11]
  have w22 : wordLen (qmE 1 + 1) ≤ W1 + 2 := by
    have := wordLen_add_le (qmE 1) 1; simp only [wordLen_one] at this; omega
  have w23 : wordLen (-1 - qmE 1) ≤ W1 + 2 := by
    have := wordLen_sub_le (-1) (qmE 1)
    have hm1 : wordLen (-1 : ℤ) = 2 := by simp [wordLen]
    omega
  refine spec_seq' st3 ?_
  rcases lt_or_ge 0 (qmE 1 + 1) with hC1 | hC1
  · refine spec_ite_pos (by rw [c22]; exact hC1) ?_
    refine callC _ 2 (fun h => by omega) (MGood_tick G₃ _) (by simp [c3_16]) (by simp [co₃]) ?_
    simp only [Config.tick_cost, testCost, c22]; unfold midOver; omega
  refine spec_ite_neg (by rw [c22]; exact hC1) ?_
  rcases lt_or_ge 0 (-1 - qmE 1) with hD | hD
  · refine spec_ite_pos (by simp [c23]; omega) ?_
    refine callC _ 3 (fun h => by omega) (MGood_tick (MGood_tick G₃ _) _) (by simp [c3_16])
      (by simp [co₃]) ?_
    simp only [Config.tick_cost, testCost, Config.tick_mem, c22, c23]; unfold midOver; omega
  refine spec_ite_neg (by simp [c23]; omega) ?_
  have hab : qmE 0 = 1 ∧ qmE 1 = -1 := ⟨hv, by omega⟩
  refine (spec_NOSOL_at ω _ _ le_rfl).conseq (fun _ _ h => h) ?_
  rintro _ c' _ _ _ ⟨o1, o2, o3⟩
  refine ⟨by rw [hX hab]; simpa using o1, by simpa [co₃] using o2, ?_⟩
  simp only [Config.tick_cost, testCost, Config.tick_mem, c22, c23] at o3 ⊢; unfold midOver; omega

end PIPE
end SubsetSumPartialMatch.SubsetSum


