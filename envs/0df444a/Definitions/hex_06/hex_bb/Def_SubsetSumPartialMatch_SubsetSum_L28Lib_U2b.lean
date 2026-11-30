-- Prove2me | Definitions.hex_06.hex_bb.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U2b
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U2b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:45.774904+00:00
-- url     : https://prove2.me/theorems/06bb9151-1267-5393-8a01-f293eb20baa8
-- title:
--   L28 library U2b: the RAM epilogue
-- statement:
--   The full epilogue of the Lemma 2.8 program: setup of the copy, the copy loop of library U2a and the final output write, with exact memory and cost specifications.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_c9.hex_c3.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_X2
section SProB2

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28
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
  have w1 := wl_nat_mono (show K ≤ frameAddr K t 9 by unfold frameAddr; omega)
  have w2 := wl_nat_mono (show 10 * K ≤ frameAddr K t 9 by unfold frameAddr; omega)
  have w3 := wl_nat_mono (show t ≤ frameAddr K t 9 by unfold frameAddr; omega)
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
        unfold frameAddr; exact Nat.add_le_add_right (Nat.mul_le_mul_right K (by omega)) t)
      have w2 := wl_nat_mono (show K ≤ frameAddr K t 9 by unfold frameAddr; omega)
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
        unfold frameAddr; exact Nat.add_le_add_right (Nat.mul_le_mul_right K (by omega)) t)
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
  have w1 := wl_nat_mono (show K ≤ frameAddr K t 10 by unfold frameAddr; omega)
  have w2 := wl_nat_mono (show 11 * K ≤ frameAddr K t 10 by unfold frameAddr; omega)
  have w3 := wl_nat_mono (show t ≤ frameAddr K t 10 by unfold frameAddr; omega)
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
    linarith only [k1, s4, l4]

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
    have e : ∀ A F : ℕ, n * (2 * A + 2 * Wv + 2 * A + A + 300 + F) ≤ n * (7 * A + 2 * Wv + 300 + F) :=
      fun A F => Nat.mul_le_mul_left n (by omega)
    have e' := e (wordLen (((n + 13) * K : ℕ) : ℤ)) (forCost 7 4 n)
    linarith only [acost, bcost, e']

end L28
end SubsetSumPartialMatch.SubsetSum

end SProB2


