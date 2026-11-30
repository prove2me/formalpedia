-- Prove2me | Definitions.hex_71.hex_e2.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_C
-- name    : SubsetSumPartialMatch_SubsetSum_TOPLib_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:43:52.336149+00:00
-- url     : https://prove2.me/theorems/71e286ba-8cfd-4e46-b0b9-dc57d52aa104
-- title:
--   VM epilogue and functional straight-line micro-ops
-- statement:
--   Library part C for the composition of Theorem 2.2.
--
--   It contains:
--
--   1. The raw epilogue, which copies a chosen frame to the output cells $0,\dots,\ell$, with its exact output and cost.
--   2. A language of register micro-operations, whose straight-line programs are specified functionally.
--
--   **Formalization Note** All statements are proved.
-- source:
--   Infrastructure for the proof of Theorem 2.2 (pp. 10-15) of the mission source paper; RAM model of Def_SubsetSumPartialMatch_SubsetSum_RAM

import Mathlib
import Definitions.hex_fd.hex_f5.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_B
import Definitions.hex_c6.hex_59.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Util


namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

/-! ## Epilogue: copy the output frame to the output cells -/

def epiBody : List Instr := [Instr.load 3 2, Instr.store 1 3, Instr.add 2 2 0, Instr.add 1 1 4]

theorem epiBody_exec (ω : ℕ → Bool) (c : Config) (A k K : ℕ) (h2 : c.mem 2 = (A : ℤ))
    (h1 : c.mem 1 = ((10 + k : ℕ) : ℤ)) (h0 : c.mem 0 = (K : ℤ)) (h4 : c.mem 4 = 1)
    (hA : 10 + k < A) :
    (execs epiBody ω c).mem = Function.update (Function.update (Function.update
      (Function.update c.mem 3 (c.mem A)) (10 + k) (c.mem A)) 2 ((A + K : ℕ) : ℤ)) 1
        ((10 + k + 1 : ℕ) : ℤ) ∧
    (execs epiBody ω c).coins = c.coins ∧
    (execs epiBody ω c).cost ≤ c.cost + 2 * wordLen ((A + K : ℕ) : ℤ) + 2 * wordLen (c.mem A) +
      2 * wordLen ((10 + k + 1 : ℕ) : ℤ) + wordLen (K : ℤ) + 300 := by
  have n2 : (2 : ℕ) ≠ 10 + k := by omega
  have n0 : (0 : ℕ) ≠ 10 + k := by omega
  have n1 : (1 : ℕ) ≠ 10 + k := by omega
  have n4 : (4 : ℕ) ≠ 10 + k := by omega
  have n3 : (3 : ℕ) ≠ 10 + k := by omega
  have nA3 : A ≠ 3 := by omega
  simp only [epiBody, execs_cons, execs_nil, exec, Config.write, h2, Int.natAbs_natCast]
  simp only [Function.update_self, Function.update_of_ne nA3]
  rw [Function.update_of_ne (show (1:ℕ) ≠ 3 by decide), h1, Int.natAbs_natCast,
    Function.update_of_ne n2, Function.update_of_ne (show (2:ℕ) ≠ 3 by decide), h2,
    Function.update_of_ne n0, Function.update_of_ne (show (0:ℕ) ≠ 3 by decide), h0,
    Function.update_of_ne (show (1:ℕ) ≠ 2 by decide), Function.update_of_ne n1,
    Function.update_of_ne (show (1:ℕ) ≠ 3 by decide), h1,
    Function.update_of_ne (show (4:ℕ) ≠ 2 by decide), Function.update_of_ne n4,
    Function.update_of_ne (show (4:ℕ) ≠ 3 by decide), h4]
  have e1 : (A : ℤ) + K = ((A + K : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((10 + k : ℕ) : ℤ) + 1 = ((10 + k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2]
  refine ⟨rfl, trivial, ?_⟩
  have := wl_nat_mono (show A ≤ A + K by omega)
  have := wl_nat_mono (show 10 + k ≤ 10 + k + 1 by omega)
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 1) (by omega)
  have := adr_small (k := 2) (by omega)
  have := adr_small (k := 3) (by omega)
  have := adr_small (k := 4) (by omega)
  have : wordLen (1 : ℤ) = 2 := wordLen_one
  omega

def epiInv (K t : ℕ) (c₀ : Config) (k : ℕ) (c : Config) : Prop :=
  c.mem 0 = K ∧ c.mem 6 = t ∧ c.mem 1 = ((10 + k : ℕ) : ℤ) ∧ c.mem 4 = 1 ∧
    c.mem 2 = ((frameAddr K t (10 + k) : ℕ) : ℤ) ∧
    (∀ i < k, c.mem (10 + i) = c₀.mem (frameAddr K t (10 + i))) ∧
    (∀ a, K ≤ a → c.mem a = c₀.mem a)

theorem spec_epiLoop (ω : ℕ → Bool) (K t n Wv : ℕ) (htK : t < K) (hnK : 10 + n < K) :
    Spec ω (Block.forDown 7 4 (Block.straight epiBody))
      (fun c => epiInv K t c 0 c ∧ c.mem 7 = n ∧ c.mem 4 = 1 ∧
        ∀ i < n, wordLen (c.mem (frameAddr K t (10 + i))) ≤ Wv)
      (fun c c' => epiInv K t c n c' ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (2 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wv +
          2 * wordLen (((n + 13) * K : ℕ) : ℤ) + wordLen (((n + 13) * K : ℕ) : ℤ) + 300 +
          forCost 7 4 n) + (adrLen 7 + 3)) := by
  set Wa := wordLen (((n + 13) * K : ℕ) : ℤ)
  let I : Config → ℕ → Config → Prop := fun c₀ k c => epiInv K t c₀ k c ∧
    ∀ i < n, wordLen (c₀.mem (frameAddr K t (10 + i))) ≤ Wv
  have h := spec_forDown (ω := ω) (rn := 7) (r1 := 4) (B := Block.straight epiBody)
    (by decide) n I (2 * Wa + 2 * Wv + 2 * Wa + Wa + 300) ?hI ?hbody
  · refine h.conseq (fun c _ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h4⟩, h2, h3⟩) ?_
    rintro c c' _ _ _ ⟨⟨hI, _⟩, _, _, hco, hcost⟩
    exact ⟨hI, hco, hcost⟩
  case hI =>
    rintro c₀ k c c' ⟨⟨h0, h6, h1, h4, h2, hcp, hfr⟩, hw⟩ hsame _
    refine ⟨⟨by rw [hsame 0 (by decide)]; exact h0, by rw [hsame 6 (by decide)]; exact h6,
      by rw [hsame 1 (by decide)]; exact h1, by rw [hsame 4 (by decide)]; exact h4,
      by rw [hsame 2 (by decide)]; exact h2, fun i hi => by rw [hsame _ (by omega)]; exact hcp i hi,
      fun a ha => by rw [hsame a (by omega)]; exact hfr a ha⟩, hw⟩
  case hbody =>
    intro c₀ k hk
    refine (spec_straight ω epiBody (by simp [epiBody, Instr.NonJump])).conseq
      (fun _ _ _ => trivial) ?_
    rintro c c' _ _ ⟨⟨⟨h0, h6, h1, h4, h2, hcp, hfr⟩, hw⟩, h7, _⟩ rfl
    have hA : 10 + k < frameAddr K t (10 + k) := by
      have := le_frameAddr K t (10 + k); omega
    obtain ⟨m, co, ct⟩ := epiBody_exec ω c (frameAddr K t (10 + k)) k K h2 h1 h0 h4 hA
    have hval : c.mem (frameAddr K t (10 + k)) = c₀.mem (frameAddr K t (10 + k)) :=
      hfr _ (le_frameAddr K t _)
    have hfa : frameAddr K t (10 + k) + K = frameAddr K t (10 + (k + 1)) := by
      unfold frameAddr; ring
    simp only []
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hw⟩, ?_, ?_, co, ?_⟩
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h0
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h6
    · rw [m, Function.update_self]; rfl
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h4
    · rw [m, Function.update_of_ne (by decide), Function.update_self, hfa]
    · intro i hi
      rw [m, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self, hval]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hcp i (by omega)
    · intro a ha
      rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact hfr a ha
    · rw [m]; simp (disch := omega) only [Function.update_of_ne, h7]
    · rw [m]; simp (disch := omega) only [Function.update_of_ne, h4]
    · have w1 : wordLen ((frameAddr K t (10 + k) + K : ℕ) : ℤ) ≤ Wa := wl_nat_mono (by
        unfold frameAddr; nlinarith)
      have w2 : wordLen ((10 + k + 1 : ℕ) : ℤ) ≤ Wa := wl_nat_mono (by nlinarith)
      have w3 : wordLen (K : ℤ) ≤ Wa := wl_nat_mono (by nlinarith)
      have w4 : wordLen (c.mem (frameAddr K t (10 + k))) ≤ Wv := by rw [hval]; exact hw k hk
      show (execs epiBody ω c).cost ≤ c.cost + (2 * Wa + 2 * Wv + 2 * Wa + Wa + 300)
      rw [hfa] at ct
      have w1' : wordLen ((frameAddr K t (10 + (k + 1)) : ℕ) : ℤ) ≤ Wa := by rw [← hfa]; exact w1
      clear_value Wa
      generalize wordLen ((frameAddr K t (10 + (k + 1)) : ℕ) : ℤ) = x1 at *
      generalize wordLen (c.mem (frameAddr K t (10 + k))) = x2 at *
      generalize wordLen ((10 + k + 1 : ℕ) : ℤ) = x3 at *
      generalize wordLen (K : ℤ) = x4 at *
      clear * - ct w1' w2 w3 w4
      generalize (execs epiBody ω c).cost = y at *
      linarith

def tailA1 : List Instr := [Instr.const 9 10, Instr.mul 9 9 0, Instr.add 9 9 6]

def subsFrom : ℕ → List Instr
  | 0 => []
  | j + 1 => Instr.sub j (j + 1) 0 :: subsFrom j

def loadsUpTo : ℕ → List Instr
  | 0 => []
  | j + 1 => loadsUpTo j ++ [Instr.load j j]

theorem frameAddr_succ_sub (K t d : ℕ) :
    ((frameAddr K t (d + 1) : ℕ) : ℤ) - (K : ℤ) = ((frameAddr K t d : ℕ) : ℤ) := by
  unfold frameAddr; push_cast; ring

theorem tailA1_exec (ω : ℕ → Bool) (c : Config) (K t : ℕ) (h0 : c.mem 0 = K) (h6 : c.mem 6 = t) :
    (execs tailA1 ω c).mem = Function.update c.mem 9 ((frameAddr K t 9 : ℕ) : ℤ) ∧
    (execs tailA1 ω c).coins = c.coins ∧
    (execs tailA1 ω c).cost ≤ c.cost + 8 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 200 := by
  simp only [tailA1, execs_cons, execs_nil, exec, Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    h0, h6]
  have e : (10 : ℤ) * K + t = ((frameAddr K t 9 : ℕ) : ℤ) := by unfold frameAddr; push_cast; ring
  rw [e]
  refine ⟨rfl, trivial, ?_⟩
  have w1 := wl_nat_mono (show K ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
  have w2 := wl_nat_mono (show 10 * K ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
  have w3 := wl_nat_mono (show t ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
  have e2 : (10 : ℤ) * K = ((10 * K : ℕ) : ℤ) := by push_cast; ring
  rw [e2]
  have c10 : wordLen (10 : ℤ) = 5 := by decide
  rw [c10]
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 6) (by omega)
  have := adr_small (k := 9) (by omega)
  generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
  generalize wordLen (K : ℤ) = x at *
  generalize wordLen ((10 * K : ℕ) : ℤ) = y at *
  generalize wordLen (t : ℤ) = z at *
  linarith

theorem subs_exec (ω : ℕ → Bool) (K t : ℕ) (hK : 10 ≤ K) : ∀ j, j ≤ 9 → ∀ c : Config,
    (1 ≤ j → c.mem 0 = K) → c.mem j = ((frameAddr K t j : ℕ) : ℤ) →
    (∀ a, a ≤ j → (execs (subsFrom j) ω c).mem a = ((frameAddr K t a : ℕ) : ℤ)) ∧
    (∀ a, j < a → (execs (subsFrom j) ω c).mem a = c.mem a) ∧
    (execs (subsFrom j) ω c).coins = c.coins ∧
    (execs (subsFrom j) ω c).cost ≤ c.cost + j * (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100)
  | 0, _, c, _, hj => by
    refine ⟨fun a ha => ?_, fun a _ => rfl, rfl, by simp [subsFrom]⟩
    have : a = 0 := by omega
    subst this; exact hj
  | j + 1, hj9, c, h0, hj => by
    have h0' := h0 (by omega)
    set c' := exec (Instr.sub j (j + 1) 0) ω c with hc'
    have m' : c'.mem = Function.update c.mem j ((frameAddr K t j : ℕ) : ℤ) := by
      simp only [hc', exec, Config.write, hj, h0', frameAddr_succ_sub]
    have k' : c'.cost = c.cost + (1 + adrLen j + adrLen (j + 1) + adrLen 0 +
        wordLen ((frameAddr K t (j + 1) : ℕ) : ℤ) + wordLen (K : ℤ)) := by
      simp only [hc', exec, Config.write, hj, h0']
    have o' : c'.coins = c.coins := rfl
    obtain ⟨r1, r2, r3, r4⟩ := subs_exec ω K t hK j (by omega) c'
      (fun hj1 => by rw [m', Function.update_of_ne (by omega)]; exact h0')
      (by rw [m', Function.update_self])
    have hex : execs (subsFrom (j + 1)) ω c = execs (subsFrom j) ω c' := rfl
    rw [hex]
    refine ⟨fun a ha => ?_, fun a ha => ?_, by rw [r3, o'], ?_⟩
    · by_cases haj : a ≤ j
      · exact r1 a haj
      · have : a = j + 1 := by omega
        subst this; rw [r2 _ (by omega), m', Function.update_of_ne (by omega), hj]
    · rw [r2 _ (by omega), m', Function.update_of_ne (by omega)]
    · have w1 := wl_nat_mono (show frameAddr K t (j + 1) ≤ frameAddr K t 9 by
        unfold frameAddr; nlinarith)
      have w2 := wl_nat_mono (show K ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
      have := adr_small (k := 0) (by omega)
      have := adr_small (k := j) (by omega)
      have := adr_small (k := j + 1) (by omega)
      rw [k'] at r4
      have e : (j + 1) * (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100) =
        j * (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100) +
          (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100) := by ring
      rw [e]
      generalize (execs (subsFrom j) ω c').cost = y at *
      generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
      generalize j * (2 * W + 100) = z at *
      generalize wordLen ((frameAddr K t (j + 1) : ℕ) : ℤ) = x1 at *
      generalize wordLen (K : ℤ) = x2 at *
      linarith

theorem loads_exec (ω : ℕ → Bool) (K t Wv : ℕ) (hK : 10 ≤ K) (c : Config)
    (hc : ∀ a, a < 10 → c.mem a = ((frameAddr K t a : ℕ) : ℤ))
    (hv : ∀ a, a < 10 → wordLen (c.mem (frameAddr K t a)) ≤ Wv) : ∀ j, j ≤ 10 →
    (∀ a, a < j → (execs (loadsUpTo j) ω c).mem a = c.mem (frameAddr K t a)) ∧
    (∀ a, j ≤ a → (execs (loadsUpTo j) ω c).mem a = c.mem a) ∧
    (execs (loadsUpTo j) ω c).coins = c.coins ∧
    (execs (loadsUpTo j) ω c).cost ≤ c.cost + j * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50)
  | 0, _ => ⟨fun a ha => absurd ha (by omega), fun a _ => rfl, rfl, by simp [loadsUpTo]⟩
  | j + 1, hj => by
    obtain ⟨r1, r2, r3, r4⟩ := loads_exec ω K t Wv hK c hc hv j (by omega)
    set cj := execs (loadsUpTo j) ω c
    have hjj : cj.mem j = ((frameAddr K t j : ℕ) : ℤ) := by rw [r2 j le_rfl]; exact hc j (by omega)
    have hfa : ∀ a, cj.mem (frameAddr K t a) = c.mem (frameAddr K t a) := fun a =>
      r2 _ (by have := le_frameAddr K t a; omega)
    have hex : execs (loadsUpTo (j + 1)) ω c = exec (Instr.load j j) ω cj := by
      simp only [loadsUpTo, execs_append, execs_cons, execs_nil]; rfl
    have m' : (exec (Instr.load j j) ω cj).mem =
        Function.update cj.mem j (c.mem (frameAddr K t j)) := by
      simp only [exec, Config.write, hjj, Int.natAbs_natCast, hfa]
    have k' : (exec (Instr.load j j) ω cj).cost = cj.cost + (1 + adrLen j + adrLen j +
        wordLen ((frameAddr K t j : ℕ) : ℤ) + wordLen (c.mem (frameAddr K t j))) := by
      simp only [exec, Config.write, hjj, Int.natAbs_natCast, hfa]
    rw [hex]
    refine ⟨fun a ha => ?_, fun a ha => ?_, by rw [← r3]; rfl, ?_⟩
    · rw [m']
      by_cases haj : a = j
      · subst haj; rw [Function.update_self]
      · rw [Function.update_of_ne haj]; exact r1 a (by omega)
    · rw [m', Function.update_of_ne (by omega)]; exact r2 a (by omega)
    · rw [k']
      have w1 := wl_nat_mono (show frameAddr K t j ≤ frameAddr K t 9 by
        unfold frameAddr; nlinarith)
      have w2 := hv j (by omega)
      have := adr_small (k := j) (by omega)
      have e : (j + 1) * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50) =
        j * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50) +
          (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50) := by ring
      rw [e]
      generalize cj.cost = y at *
      generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
      generalize j * (W + Wv + 50) = z at *
      generalize wordLen ((frameAddr K t j : ℕ) : ℤ) = x1 at *
      generalize wordLen (c.mem (frameAddr K t j)) = x2 at *
      linarith

def epiSetup2 : List Instr := [Instr.const 2 11, Instr.mul 2 2 0, Instr.add 2 2 6, Instr.const 1 10,
  Instr.const 4 1]

theorem epiSetup2_exec (ω : ℕ → Bool) (c : Config) (K t : ℕ) (h0 : c.mem 0 = K)
    (h6 : c.mem 6 = t) :
    (execs epiSetup2 ω c).mem = Function.update (Function.update (Function.update c.mem 2
      ((frameAddr K t 10 : ℕ) : ℤ)) 1 10) 4 1 ∧
    (execs epiSetup2 ω c).coins = c.coins ∧
    (execs epiSetup2 ω c).cost ≤ c.cost + 8 * wordLen ((frameAddr K t 10 : ℕ) : ℤ) + 300 := by
  simp only [epiSetup2, execs_cons, execs_nil, exec, Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    h0, h6]
  have e : (11 : ℤ) * K + t = ((frameAddr K t 10 : ℕ) : ℤ) := by unfold frameAddr; push_cast; ring
  rw [e]
  refine ⟨rfl, trivial, ?_⟩
  have w1 := wl_nat_mono (show K ≤ frameAddr K t 10 by unfold frameAddr; nlinarith)
  have w2 := wl_nat_mono (show 11 * K ≤ frameAddr K t 10 by unfold frameAddr; nlinarith)
  have w3 := wl_nat_mono (show t ≤ frameAddr K t 10 by unfold frameAddr; nlinarith)
  have e2 : (11 : ℤ) * K = ((11 * K : ℕ) : ℤ) := by push_cast; ring
  rw [e2]
  have c11 : wordLen (11 : ℤ) = 5 := by decide
  have c10 : wordLen (10 : ℤ) = 5 := by decide
  have c1 : wordLen (1 : ℤ) = 2 := by decide
  rw [c11, c10, c1]
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 1) (by omega)
  have := adr_small (k := 2) (by omega)
  have := adr_small (k := 4) (by omega)
  have := adr_small (k := 6) (by omega)
  generalize wordLen ((frameAddr K t 10 : ℕ) : ℤ) = W at *
  generalize wordLen (K : ℤ) = x at *
  generalize wordLen ((11 * K : ℕ) : ℤ) = y at *
  generalize wordLen (t : ℤ) = z at *
  linarith

def epiCode (rE rT : ℕ) : Block :=
  (S1 (ldR 7 rE ++ ldR 6 rT ++ epiSetup2)).seq ((Block.forDown 7 4 (S1 epiBody)).seq
    (S1 (tailA1 ++ subsFrom 9 ++ loadsUpTo 10)))


theorem epiPre_exec (ω : ℕ → Bool) (c : Config) (K rE rT n t : ℕ) (hrE : rE < 100)
    (hrT : rT < 100) (h0 : c.mem 0 = K) (hK : 10 ≤ K) (hn : c.mem (frameAddr K 1 rE) = n)
    (ht : c.mem (frameAddr K 1 rT) = t) :
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 0 = K ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 6 = t ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 7 = n ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 1 = ((10 + 0 : ℕ) : ℤ) ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 4 = 1 ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 2 = ((frameAddr K t (10 + 0) : ℕ) : ℤ) ∧
    (∀ a, K ≤ a → (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem a = c.mem a) ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).coins = c.coins ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).cost ≤ c.cost + 3 * Pc K (wordLen (n : ℤ)) +
      3 * Pc K (wordLen (t : ℤ)) + 8 * wordLen ((frameAddr K t 10 : ℕ) : ℤ) + 300 := by
  rw [execs_append, execs_append]
  obtain ⟨m1, o1, k1⟩ := execs_ldR ω 7 rE hrE (by decide) (by decide) (by decide) c h0 hK
  set c1 := execs (ldR 7 rE) ω c
  have f1 : ∀ a, K ≤ a → c1.mem a = c.mem a := fun a ha => by
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have h0' : c1.mem 0 = K := by
    rw [m1]; simp (disch := decide) only [Function.update_of_ne]; exact h0
  obtain ⟨m2, o2, k2⟩ := execs_ldR ω 6 rT hrT (by decide) (by decide) (by decide) c1 h0' hK
  set c2 := execs (ldR 6 rT) ω c1
  have f2 : ∀ a, K ≤ a → c2.mem a = c.mem a := fun a ha => by
    rw [m2, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact f1 a ha
  have h0'' : c2.mem 0 = K := by
    rw [m2]; simp (disch := decide) only [Function.update_of_ne]; exact h0'
  have h6 : c2.mem 6 = t := by
    rw [m2, Function.update_self, f1 _ (le_frameAddr K 1 rT), ht]
  have h7 : c2.mem 7 = n := by
    rw [m2]; simp (disch := decide) only [Function.update_of_ne]
    rw [m1, Function.update_self, hn]
  obtain ⟨m3, o3, k3⟩ := epiSetup2_exec ω c2 K t h0'' h6
  rw [m3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Function.update_of_ne]; exact h0''
  · simp (disch := decide) only [Function.update_of_ne]; exact h6
  · simp (disch := decide) only [Function.update_of_ne]; exact h7
  · rw [Function.update_of_ne (by decide), Function.update_self]; rfl
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
  · intro a ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact f2 a ha
  · rw [o3, o2, o1]
  · have e1 : c.mem (frameAddr K 1 rE) = n := hn
    rw [e1] at k1
    have e2 : c1.mem (frameAddr K 1 rT) = t := by rw [f1 _ (le_frameAddr K 1 rT), ht]
    rw [e2] at k2
    generalize Pc K (wordLen (n : ℤ)) = x at *
    generalize Pc K (wordLen (t : ℤ)) = y at *
    generalize wordLen ((frameAddr K t 10 : ℕ) : ℤ) = z at *
    generalize c1.cost = a1 at *
    generalize c2.cost = a2 at *
    generalize (execs epiSetup2 ω c2).cost = a3 at *
    omega

theorem execs_tail_exec (ω : ℕ → Bool) (c : Config) (K t Wv : ℕ) (hK : 10 ≤ K)
    (h0 : c.mem 0 = K) (h6 : c.mem 6 = t)
    (hv : ∀ a, a < 10 → wordLen (c.mem (frameAddr K t a)) ≤ Wv) :
    (∀ a, a < 10 → (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).mem a =
      c.mem (frameAddr K t a)) ∧
    (∀ a, 10 ≤ a → a < K → (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).mem a = c.mem a) ∧
    (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).coins = c.coins ∧
    (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).cost ≤ c.cost +
      40 * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 100) := by
  rw [execs_append, execs_append]
  obtain ⟨m1, o1, k1⟩ := tailA1_exec ω c K t h0 h6
  set c1 := execs tailA1 ω c
  obtain ⟨s1, s2, s3, s4⟩ := subs_exec ω K t hK 9 le_rfl c1
    (fun _ => by rw [m1, Function.update_of_ne (by decide)]; exact h0)
    (by rw [m1, Function.update_self])
  set c2 := execs (subsFrom 9) ω c1
  have fr : ∀ a, c2.mem (frameAddr K t a) = c.mem (frameAddr K t a) := fun a => by
    have := le_frameAddr K t a
    rw [s2 _ (by omega), m1, Function.update_of_ne (by omega)]
  obtain ⟨l1, l2, l3, l4⟩ := loads_exec ω K t Wv hK c2 (fun a ha => s1 a (by omega))
    (fun a ha => by rw [fr]; exact hv a ha) 10 le_rfl
  refine ⟨fun a ha => by rw [l1 a ha, fr], fun a ha haK => ?_, by rw [l3, s3, o1], ?_⟩
  · rw [l2 a ha, s2 a (by omega), m1, Function.update_of_ne (by omega)]
  · generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
    generalize c1.cost = a1 at *
    generalize c2.cost = a2 at *
    generalize (execs (loadsUpTo 10) ω c2).cost = a3 at *
    nlinarith

theorem outputOf_eq_of (c : Config) (ℓ : ℕ) (f : ℕ → ℤ) (h0 : c.mem 0 = ℓ)
    (h : ∀ i < ℓ, c.mem (i + 1) = f i) : outputOf c = (List.range ℓ).map f := by
  unfold outputOf
  rw [h0, Int.toNat_natCast]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem spec_epiCode (ω : ℕ → Bool) (K rE rT n t ℓ Wv : ℕ) (hrE : rE < 100) (hrT : rT < 100)
    (hK : 10 ≤ K) (htK : t < K) (hnK : 10 + n < K) (hℓ : ℓ ≤ n + 9) :
    Spec ω (epiCode rE rT)
      (fun c => c.mem 0 = K ∧ c.mem (frameAddr K 1 rE) = n ∧ c.mem (frameAddr K 1 rT) = t ∧
        c.mem (frameAddr K t 0) = ℓ ∧ ∀ i < n + 10, wordLen (c.mem (frameAddr K t i)) ≤ Wv)
      (fun c c' => outputOf c' = (List.range ℓ).map (fun i => c.mem (frameAddr K t (i + 1))) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + 3 * Pc K (wordLen (n : ℤ)) + 3 * Pc K (wordLen (t : ℤ)) +
          8 * wordLen ((frameAddr K t 10 : ℕ) : ℤ) + 300 +
          (n * (7 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wv + 300 + forCost 7 4 n) +
            (adrLen 7 + 3)) + 40 * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 100)) := by
  have hA := spec_straight ω (ldR 7 rE ++ ldR 6 rT ++ epiSetup2)
    (by simp [ldR, regAddr, epiSetup2, Instr.NonJump])
  have hB := spec_epiLoop ω K t n Wv htK hnK
  have hC := spec_straight ω (tailA1 ++ subsFrom 9 ++ loadsUpTo 10)
    (by simp [tailA1, subsFrom, loadsUpTo, Instr.NonJump])
  unfold epiCode
  refine Spec.of_forall fun c₀ _ hpre => ?_
  obtain ⟨h0, hn, ht, hl, hw⟩ := hpre
  obtain ⟨a0, a6, a7, a1, a4, a2, afr, aco, acost⟩ := epiPre_exec ω c₀ K rE rT n t hrE hrT h0 hK hn ht
  generalize hc1 : execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c₀ = c₁ at *
  have hBC := spec_seq hB hC (fun _ _ _ _ _ _ => trivial)
  have hA' := hA.conseq (pre' := fun c => c = c₀)
    (post' := fun c c' => c' = { execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c with pc := 0 } ∧
      c = c₀) (fun _ _ _ => trivial) (fun c c' _ _ hc h => ⟨h, hc⟩)
  have hall := spec_seq hA' hBC (by
    rintro c c' _ _ _ ⟨hc', hc⟩
    subst hc; rw [hc1] at hc'; subst hc'
    refine ⟨⟨a0, a6, a1, a4, a2, fun i hi => absurd hi (by omega), fun a _ => rfl⟩, a7, a4,
      fun i hi => ?_⟩
    show wordLen (c₁.mem _) ≤ Wv
    rw [afr _ (le_frameAddr K t _)]; exact hw _ (by omega))
  refine hall.conseq (fun c _ h => h) ?_
  rintro c c'' _ _ hc ⟨c', _, ⟨hc', -⟩, c2, _, ⟨⟨b0, b6, -, -, -, bcp, bfr⟩, bco, bcost⟩, rfl⟩
  subst hc; rw [hc1] at hc'; subst hc'
  have hfr2 : ∀ a, c2.mem (frameAddr K t a) = c.mem (frameAddr K t a) := fun a => by
    rw [bfr _ (le_frameAddr K t a)]; exact afr _ (le_frameAddr K t a)
  obtain ⟨t1, t2, t3, t4⟩ := execs_tail_exec ω c2 K t Wv hK b0 b6
    (fun a ha => by rw [hfr2]; exact hw a (by omega))
  refine ⟨?_, ?_, ?_⟩
  · apply outputOf_eq_of
    · rw [t1 0 (by decide), hfr2, hl]
    intro i hi
    by_cases h10 : i + 1 < 10
    · rw [t1 _ h10, hfr2]
    · rw [t2 _ (by omega) (by omega)]
      have e : i + 1 = 10 + (i - 9) := by omega
      rw [e, bcp _ (by omega)]
      rw [afr _ (le_frameAddr K t _)]
  · dsimp only
    rw [t3, bco, aco]
  · dsimp only
    refine le_trans t4 ?_
    clear t1 t2 t3 t4 bcp bfr hfr2
    generalize c2.cost = y at *
    generalize c₁.cost = x at *
    nlinarith

end TOP
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

/-! ## Straight-line register micro-ops with functional semantics -/

inductive Op where
  | set (r : ℕ) (v : ℤ)
  | add (r a b : ℕ)
  | sub (r a b : ℕ)
  | mul (r a b : ℕ)
  | div (r a b : ℕ)
  | rd (r x y : ℕ)
  | wr (x y s : ℕ)
  | phys (r x : ℕ)

def Op.code : Op → List Instr
  | .set r v => pSet r v
  | .add r a b => pAdd r a b
  | .sub r a b => pSub r a b
  | .mul r a b => pMul r a b
  | .div r a b => pDiv r a b
  | .rd r x y => pRd r x y
  | .wr x y s => pWr x y s
  | .phys r x => pPhys r x

def Op.regs : Op → Prop
  | .set r _ => r < 100
  | .add r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .sub r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .mul r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .div r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .rd r x y => r < 100 ∧ x < 100 ∧ y < 100
  | .wr x y s => x < 100 ∧ y < 100 ∧ s < 100
  | .phys r x => r < 100 ∧ x < 100

instance (o : Op) : Decidable o.regs := by cases o <;> unfold Op.regs <;> infer_instance

def Op.sem (low : ℕ → ℤ) : Op → St → St
  | .set r v, σ => vupd σ 1 r v
  | .add r a b, σ => vupd σ 1 r (σ 1 a + σ 1 b)
  | .sub r a b, σ => vupd σ 1 r (σ 1 a - σ 1 b)
  | .mul r a b, σ => vupd σ 1 r (σ 1 a * σ 1 b)
  | .div r a b, σ => vupd σ 1 r (σ 1 a / σ 1 b)
  | .rd r x y, σ => vupd σ 1 r (σ (σ 1 x).toNat (σ 1 y).toNat)
  | .wr x y s, σ => vupd σ (σ 1 x).toNat (σ 1 y).toNat (σ 1 s)
  | .phys r x, σ => vupd σ 1 r (low (σ 1 x).toNat)

def Op.ok (K Wb : ℕ) (low : ℕ → ℤ) : Op → St → Prop
  | .set _ v, _ => wordLen v ≤ Wb
  | .add _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .sub _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .mul _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .div _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .rd _ x y, σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (σ 1 y) ≤ Wb ∧ wordLen (σ (σ 1 x).toNat (σ 1 y).toNat) ≤ Wb
  | .wr x y s, σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (σ 1 y) ≤ Wb ∧ wordLen (σ 1 s) ≤ Wb
  | .phys _ x, σ => 10 ≤ σ 1 x ∧ σ 1 x < K ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (low (σ 1 x).toNat) ≤ Wb

def opsB : List Op → Block
  | [] => Block.skip
  | o :: os => (S1 o.code).seq (opsB os)

def runOps (low : ℕ → ℤ) : List Op → St → St
  | [], σ => σ
  | o :: os, σ => runOps low os (o.sem low σ)

def okOps (K Wb : ℕ) (low : ℕ → ℤ) : List Op → St → Prop
  | [], _ => True
  | o :: os, σ => o.ok K Wb low σ ∧ okOps K Wb low os (o.sem low σ)

def Op.isReg : Op → Bool
  | .wr _ _ _ => false
  | _ => true

theorem runOps_append (low : ℕ → ℤ) (a b : List Op) (σ : St) :
    runOps low (a ++ b) σ = runOps low b (runOps low a σ) := by
  induction a generalizing σ with
  | nil => rfl
  | cons o os ih => exact ih _

theorem runOps_frame (low : ℕ → ℤ) (os : List Op) (h : ∀ o ∈ os, o.isReg = true) (σ : St)
    {t : ℕ} (ht : t ≠ 1) (i : ℕ) : runOps low os σ t i = σ t i := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    simp only [runOps]
    rw [ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    have ho := h o List.mem_cons_self
    cases o <;> simp_all [Op.isReg, Op.sem, vupd_ne_t _ _ _ _ _ _ ht]

section Ops
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VT_op (Wb : ℕ) (o : Op) (ho : o.regs) :
    VT K low ω (S1 o.code) (o.ok K Wb low) (fun σ σ' => σ' = o.sem low σ) (fun _ => U K Wb) := by
  cases o with
  | set r v =>
    by_cases hv : wordLen v ≤ Wb
    · exact VT_set Wb r v ho hv |>.conseq (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    · intro P b _ c _ ⟨_, hp⟩; exact absurd hp hv
  | add r a b => exact VT_add Wb r a b ho.1 ho.2.1 ho.2.2
  | sub r a b => exact VT_sub Wb r a b ho.1 ho.2.1 ho.2.2
  | mul r a b => exact VT_mul Wb r a b ho.1 ho.2.1 ho.2.2
  | div r a b => exact VT_div Wb r a b ho.1 ho.2.1 ho.2.2
  | rd r x y => exact VT_rd Wb r x y ho.1 ho.2.1 ho.2.2
  | wr x y s => exact VT_wr Wb x y s ho.1 ho.2.1 ho.2.2
  | phys r x =>
    refine (VT_pPhys r x ho.1 ho.2).conseq (fun _ ⟨a, b, _⟩ => ⟨a, b⟩) (fun _ _ _ h => h) ?_
    rintro σ ⟨_, _, h1, h2⟩
    exact_mod_cast Pc_le_U (K := K) (by omega) 7 (by norm_num)

theorem VT_ops (Wb : ℕ) : ∀ os : List Op, (∀ o ∈ os, o.regs) →
    VT K low ω (opsB os) (okOps K Wb low os) (fun σ σ' => σ' = runOps low os σ)
      (fun _ => os.length * U K Wb)
  | [], _ => VT_skip.conseq (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => by simp)
  | o :: os, h => by
    have h1 := (VT_op (K := K) (low := low) (ω := ω) Wb o (h o List.mem_cons_self)).conseq
      (P' := okOps K Wb low (o :: os)) (fun σ hp => hp.1) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have h2 := VT_ops Wb os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine (VT_seq h1 h2 (fun σ σ' hp e => e ▸ hp.2) (fun _ => ((os.length + 1 : ℕ) : ℝ) * U K Wb)
      ?_).conseq (fun σ hp => hp) ?_ ?_
    · intro σ σ' _ _; push_cast; linarith
    · rintro σ σ'' _ ⟨σ', e1, e2⟩; rw [e2, e1]; rfl
    · intro σ _; simp only [List.length_cons]; exact le_rfl


theorem wl_le {x : ℤ} {V Wb : ℕ} (h : x.natAbs ≤ V) (hV : wordLen (V : ℤ) ≤ Wb) : wordLen x ≤ Wb :=
  le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; exact h)) hV

/-! ### Copy `low (off + i)` into frame `td` (register 12) for `a ≤ i < a + n` -/

def pcopyBody (rOff : ℕ) : Block := opsB [.add 24 rOff 21, .phys 23 24, .wr 12 21 23]

def pcopy (rOff : ℕ) : Block := vFor 21 22 11 (pcopyBody rOff)

theorem VT_pcopy (rOff : ℕ) (hr : rOff < 100) (h21 : rOff ≠ 21) (h22 : rOff ≠ 22)
    (h23 : rOff ≠ 23) (h24 : rOff ≠ 24) (td off a n V Wb : ℕ) (htd : 1 < td) (htdK : td < K)
    (hrng : ∀ i, a ≤ i → i < a + n → 10 ≤ off + i ∧ off + i < K ∧ (low (off + i)).natAbs ≤ V)
    (hV1 : off + a + n ≤ V) (hV2 : td ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) :
    VT K low ω (pcopy rOff)
      (fun σ => σ 1 12 = td ∧ σ 1 rOff = off ∧ σ 1 21 = a ∧ σ 1 22 = n ∧ σ 1 11 = 1)
      (fun σ σ' => (∀ i, a ≤ i → i < a + n → σ' td i = low (off + i)) ∧
        (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + n) → σ' t i = σ t i) ∧
        RAgr σ σ' [21, 22, 23, 24] ∧ σ' 1 21 = a + n ∧ σ' 1 22 = 0)
      (fun _ => n * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  have hU := U_nonneg (K := K) Wb
  let I : St → ℕ → St → Prop := fun σ₀ k σ =>
    σ₀ 1 12 = td ∧ σ₀ 1 rOff = off ∧ σ₀ 1 21 = a ∧ σ₀ 1 22 = n ∧
    (∀ i, a ≤ i → i < a + k → σ td i = low (off + i)) ∧
    (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + k) → σ t i = σ₀ t i) ∧
    RAgr σ₀ σ [21, 22, 23, 24]
  have hfor := VT_for (K := K) (low := low) (ω := ω) (rt := 21) (rr := 22) (r1 := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (B := pcopyBody rOff) n Wb I (3 * U K Wb) (by linarith) ?hI ?hB
  · refine hfor.conseq ?_ ?_ ?_
    · rintro σ ⟨e1, e2, e3, e4, e5⟩
      refine ⟨⟨e1, e2, e3, e4, fun i h1 h2 => by omega, fun _ _ _ _ => rfl, RAgr.refl _ _⟩,
        e4, e5, by rw [e3]; positivity, ?_, ?_⟩
      · rw [e3]; exact wl_le (by omega) hVW
      · exact wl_le (by simp; omega) hVW
    · rintro σ σ' ⟨e1, e2, e3, e4, e5⟩ ⟨⟨_, _, _, _, hcp, hfr, hag⟩, hrr, hrt, _⟩
      exact ⟨hcp, hfr, hag, by rw [hrt, e3], hrr⟩
    · intro _ _; exact le_rfl
  case hI =>
    rintro σ₀ k σ v w ⟨e1, e2, e3, e4, hcp, hfr, hag⟩
    refine ⟨e1, e2, e3, e4, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩
    · rw [vupd_ne_t _ _ _ _ _ _ (by omega), vupd_ne_t _ _ _ _ _ _ (by omega)]; exact hcp i h1 h2
    · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact hfr t i ht hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [vupd_reg_ne _ _ _ _ hx.2.1, vupd_reg_ne _ _ _ _ hx.1]; exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
  case hB =>
    intro σ₀ k hk
    have hops := VT_ops (K := K) (low := low) (ω := ω) Wb [.add 24 rOff 21, .phys 23 24, .wr 12 21 23]
      (by simp [Op.regs]; omega)
    refine hops.conseq (P' := fun σ => I σ₀ k σ ∧ σ 1 22 = ((n - k : ℕ) : ℤ) ∧
        σ 1 21 = σ₀ 1 21 + k ∧ σ 1 11 = 1) ?_ ?_ (fun _ _ => by norm_num)
    · rintro σ ⟨⟨e1, e2, e3, e4, hcp, hfr, hag⟩, hrr, hrc, hr1⟩
      have r12 : σ 1 12 = td := by rw [hag 12 (by simp)]; exact e1
      have rOf : σ 1 rOff = off := by rw [hag rOff (by simp [h21, h22, h23, h24])]; exact e2
      have r21 : σ 1 21 = ((a + k : ℕ) : ℤ) := by rw [hrc, e3]; push_cast; ring
      obtain ⟨g1, g2, g3⟩ := hrng (a + k) (by omega) (by omega)
      simp only [okOps, Op.ok, Op.sem, vupd_apply, rOf, r21, r12]
      simp only [true_and, show ¬ ((24 : ℕ) = 23) by decide, show ¬ ((12 : ℕ) = 23) by decide,
        show ¬ ((12 : ℕ) = 24) by decide, show ¬ ((21 : ℕ) = 23) by decide,
        show ¬ ((21 : ℕ) = 24) by decide, if_false, if_true, and_true, and_self]
      have e : ((off : ℤ) + ((a + k : ℕ) : ℤ)).toNat = off + (a + k) := by omega
      rw [e]
      refine ⟨⟨wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW⟩,
        ⟨by omega, by omega, wl_le (by omega) hVW, wl_le g3 hVW⟩, by omega, by omega, by omega,
        wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW, wl_le g3 hVW⟩
    · rintro σ σ' ⟨⟨e1, e2, e3, e4, hcp, hfr, hag⟩, hrr, hrc, hr1⟩ rfl
      have r12 : σ 1 12 = td := by rw [hag 12 (by simp)]; exact e1
      have rOf : σ 1 rOff = off := by rw [hag rOff (by simp [h21, h22, h23, h24])]; exact e2
      have r21 : σ 1 21 = ((a + k : ℕ) : ℤ) := by rw [hrc, e3]; push_cast; ring
      have e : ((off : ℤ) + ((a + k : ℕ) : ℤ)).toNat = off + (a + k) := by omega
      have hform : runOps low [.add 24 rOff 21, .phys 23 24, .wr 12 21 23] σ =
          vupd (vupd (vupd σ 1 24 ((off : ℤ) + ((a + k : ℕ) : ℤ))) 1 23 (low (off + (a + k))))
            td (a + k) (low (off + (a + k))) := by
        simp only [runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 23 by decide),
          vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 24 by decide),
          vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 23 by decide),
          vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 24 by decide),
          vupd_reg_ne _ _ _ _ (show (24 : ℕ) ≠ 23 by decide), vupd_same, rOf, r21, r12, e,
          Int.toNat_natCast]
      rw [hform]
      have h1td : (1 : ℕ) ≠ td := by omega
      refine ⟨⟨e1, e2, e3, e4, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩,
        ?_, ?_, ?_⟩
      · rw [vupd_apply]
        split_ifs with h
        · rw [h.2]
        · rw [vupd_ne_t _ _ _ _ _ _ h1td.symm, vupd_ne_t _ _ _ _ _ _ h1td.symm]
          exact hcp i h1 (by omega)
      · rw [vupd_apply]
        split_ifs with h
        · exact absurd ⟨h.1, by omega, by omega⟩ hn
        · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]
          exact hfr t i ht (fun ⟨h1, h2, h3⟩ => hn ⟨h1, h2, by omega⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ hx.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2]
        exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]; exact hr1

end Ops

end TOP
end SubsetSumPartialMatch.SubsetSum


