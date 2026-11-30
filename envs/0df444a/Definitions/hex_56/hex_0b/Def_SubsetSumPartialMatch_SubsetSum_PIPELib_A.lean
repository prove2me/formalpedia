-- Prove2me | Definitions.hex_56.hex_0b.Def_SubsetSumPartialMatch_SubsetSum_PIPELib_A
-- name    : SubsetSumPartialMatch_SubsetSum_PIPELib_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:13:17.155223+00:00
-- url     : https://prove2.me/theorems/560bc79a-a7c8-4b35-b4f2-1b8d9b46efce
-- title:
--   Pipeline library I: output epilogue and pointer-copy loops on the log-cost RAM
-- statement:
--   Reusable code blocks with proved cost specifications for the logarithmic-cost RAM, used to compose two deterministic programs into one.
--
--   1. **Output epilogue.** Given a list $v_0,\dots,v_{\ell-1}$ stored in consecutive cells of a memory frame (frame $t$ occupies the addresses $(i+1)K+t$, $i\ge 0$), the block `epiCode` moves the list to cells $1,\dots,\ell$ and its length to cell $0$, so that the output of the machine is exactly $(v_0,\dots,v_{\ell-1})$. Its cost is $O\big((\log K)^2 + W + n(\log K + W)\big)$, where $W$ bounds the bit length of the moved words and $\ell \le n+9$.
--
--   2. **Counted loops with variable body cost.** A counted loop whose $k$-th iteration costs at most $C + D_k$ has total cost $n(C + O(\log n)) + \sum_{k<n} D_k + O(1)$.
--
--   3. **Pointer copy.** The block `pcopy` copies $n$ words from the arithmetic progression $\mathrm{src} + k\,s_a$ to $\mathrm{dst} + kK$ ($k<n$); its cost is linear in $n$ times the bit length of the addresses, plus twice the total bit length of the copied words.
--
--   These blocks have cost linear in the bit length of the data they move, which is what keeps the composed program within a cost of the form $c(n+1)S(\log S+1)$.
--
--   **Formalization Note** All statements are Hoare triples `Spec ω B pre post` of the RAM library, with the cost of the final configuration bounded in the post-condition.
-- source:
--   Proof infrastructure for the composition of the two stages of one attempt in the proof of Theorem 2.2 (p. 14: an attempt draws h, generates the surviving records by Lemma 2.7, and runs Lemma 2.8), mission 'Subset Sum via Partial Match'; RAM model: platform definition SubsetSumPartialMatch_SubsetSum_RAM (logarithmic-cost RAM, Cook--Reckhow 1973). Built on SubsetSumPartialMatch_SubsetSum_RAMLib_{Core,Growth,Sim,Util}.

import Mathlib
import Definitions.hex_c6.hex_59.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Util
import Definitions.hex_14.hex_82.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Growth
import Definitions.hex_15.hex_b0.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Sim


namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE

def Pc (K X : ℕ) : ℕ := (wordLen (K : ℤ) + X + 120) ^ 2

theorem Pc_mono {K X Y : ℕ} (h : X ≤ Y) : Pc K X ≤ Pc K Y := by
  unfold Pc; gcongr

theorem adrLen_le_self (d : ℕ) : adrLen d ≤ d + 1 := by
  unfold adrLen wordLen; simp only [Int.natAbs_natCast]
  have := Nat.size_le.mpr (show d < 2 ^ d from Nat.lt_two_pow_self); omega

theorem wordLen_natCast_le (d : ℕ) : wordLen (d : ℤ) ≤ d + 1 := adrLen_le_self d

theorem wordLen_succ_le' (r : ℕ) : wordLen ((r : ℤ) + 1) ≤ r + 2 := by
  have := wordLen_natCast_le (r + 1); push_cast at this; omega

/-! ## Macros (scratch cells `1 … 9`; cell `0` holds `K`) -/

/-- `cell 1 := frameAddr K 1 r` (address of VM register `r`). -/
def regAddr (r : ℕ) : List Instr :=
  [Instr.const 1 ((r : ℤ) + 1), Instr.mul 1 1 0, Instr.const 5 1, Instr.add 1 1 5]

def ldR (p r : ℕ) : List Instr := regAddr r ++ [Instr.load p 1]
section Macros
variable (ω : ℕ → Bool) {K : ℕ}

theorem execs_regAddr (r : ℕ) (hr : r < 100) (c : Config) (hK : c.mem 0 = K) :
    (execs (regAddr r) ω c).mem =
      Function.update (Function.update c.mem 5 1) 1 (frameAddr K 1 r : ℤ) ∧
    (execs (regAddr r) ω c).coins = c.coins ∧
    (execs (regAddr r) ω c).cost ≤ c.cost + 2 * Pc K 0 := by
  simp only [regAddr, execs, exec, Config.write, Function.update_apply]
  simp only [show (1 : ℕ) = 5 ↔ False by decide, show (0 : ℕ) = 5 ↔ False by decide,
    show (0 : ℕ) = 1 ↔ False by decide, if_false, if_true, hK]
  refine ⟨?_, trivial, ?_⟩
  · funext a; simp only [Function.update_apply, frameAddr_cast]
    split_ifs <;> first | rfl | (subst_vars; omega) | (push_cast; ring)
  · have h1 := wordLen_succ_le' r
    have h2 := wordLen_mul_le_add ((r : ℤ) + 1) (K : ℤ)
    have h3 := wordLen_add_le (((r : ℤ) + 1) * (K : ℤ)) 1
    have a0 := adrLen_le_self 0
    have a1 := adrLen_le_self 1
    have a5 := adrLen_le_self 5
    simp only [wordLen_one] at h3 ⊢
    have m : wordLen ((r : ℤ) + 1) * wordLen (K : ℤ) ≤ 101 * wordLen (K : ℤ) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold Pc
    nlinarith

theorem frameAddr_ne_low {a t : ℕ} (i : ℕ) (ha : a < K) : frameAddr K t i ≠ a :=
  frameAddr_ne_of_lt ha

theorem sq_ge_lin (A : ℕ) : 120 * (A + 120) ≤ (A + 120) ^ 2 := by nlinarith

theorem wordLen_regAddr_le (r : ℕ) (hr : r < 100) :
    wordLen (((r : ℤ) + 1) * (K : ℤ) + ((1 : ℕ) : ℤ)) ≤ wordLen (K : ℤ) + 104 := by
  have h1 := wordLen_add_le (((r : ℤ) + 1) * (K : ℤ)) 1
  have h2 := wordLen_mul_le_add ((r : ℤ) + 1) (K : ℤ)
  have h3 := wordLen_succ_le' r
  simp only [Nat.cast_one, wordLen_one] at h1 ⊢
  omega

theorem execs_ldR (p r : ℕ) (hr : r < 100) (hp : p < 10) (hp1 : p ≠ 1) (hp5 : p ≠ 5)
    (c : Config) (hK : c.mem 0 = K) (hK10 : 10 ≤ K) :
    (execs (ldR p r) ω c).mem =
      Function.update (Function.update (Function.update c.mem 5 1) 1 (frameAddr K 1 r : ℤ)) p
        (c.mem (frameAddr K 1 r)) ∧
    (execs (ldR p r) ω c).coins = c.coins ∧
    (execs (ldR p r) ω c).cost ≤ c.cost + 3 * Pc K (wordLen (c.mem (frameAddr K 1 r))) := by
  obtain ⟨m1, c1, k1⟩ := execs_regAddr ω r hr c hK
  rw [ldR, execs_append]
  set c' := execs (regAddr r) ω c
  have f1 : frameAddr K 1 r ≠ 1 := frameAddr_ne_low r (by omega)
  have f5 : frameAddr K 1 r ≠ 5 := frameAddr_ne_low r (by omega)
  simp only [execs, exec, Config.write, m1, c1, Function.update_self, Int.natAbs_natCast,
    Function.update_of_ne f1, Function.update_of_ne f5]
  refine ⟨trivial, trivial, ?_⟩
  have h1 := wordLen_regAddr_le (K := K) r hr
  have a1 := adrLen_le_self 1
  have ap := adrLen_le_self p
  rw [frameAddr_cast] at *
  unfold Pc at *
  have hV : (wordLen (K : ℤ) + 0 + 120) ^ 2 ≤ (wordLen (K : ℤ) + wordLen (c.mem (frameAddr K 1 r)) + 120) ^ 2 := by
    gcongr; omega
  have := sq_ge_lin (wordLen (K : ℤ) + wordLen (c.mem (frameAddr K 1 r)))
  omega

end Macros

abbrev S1 (l : List Instr) : Block := Block.straight l

theorem adr_small {k : ℕ} (hk : k ≤ 20) : adrLen k ≤ 21 := by
  have := adrLen_le_self k; omega

theorem wl_nat_mono {x y : ℕ} (h : x ≤ y) : wordLen (x : ℤ) ≤ wordLen (y : ℤ) :=
  wordLen_mono (by simp only [Int.natAbs_natCast]; exact h)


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
end PIPE
end SubsetSumPartialMatch.SubsetSum


/-! PIPE part A: counted loop with iteration-dependent cost, pointer copy loop. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Counted loop: `while mem[rn] > 0 do (B; mem[rn] := mem[rn] - mem[r1])`. -/
def loopB (rn r1 : ℕ) (B : Block) : Block :=
  Block.while rn (B.seq (Block.straight [Instr.sub rn rn r1]))

theorem loopB_noRand {rn r1 : ℕ} {B : Block} (h : B.NoRand) : (loopB rn r1 B).NoRand :=
  (h.seq (Block.noRand_straight (by simp))).while

def loopCost (rn r1 n : ℕ) : ℕ := 3 * (adrLen rn + adrLen r1 + wordLen (n : ℤ)) + 5

theorem wl_le {x : ℤ} {M : ℕ} (h0 : 0 ≤ x) (h : x ≤ M) : wordLen x ≤ wordLen (M : ℤ) :=
  wordLen_mono (by omega)

theorem wl_nat_le {x M : ℕ} (h : x ≤ M) : wordLen (x : ℤ) ≤ wordLen (M : ℤ) :=
  wordLen_mono (by simpa using h)

theorem adrLen_le_6 {d : ℕ} (h : d < 32) : adrLen d ≤ 6 := by
  have : adrLen d ≤ adrLen 31 := adrLen_mono (by omega)
  have h31 : adrLen 31 = 6 := by decide
  omega


theorem execs_append (l₁ l₂ : List Instr) (ω : ℕ → Bool) (c : Config) :
    execs (l₁ ++ l₂) ω c = execs l₂ ω (execs l₁ ω c) := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]

theorem spec_loopS {ω : ℕ → Bool} {rn r1 : ℕ} {B : Block} (hr : rn ≠ r1) (n : ℕ)
    (I : Config → ℕ → Config → Prop) (C : ℕ) (D : Config → ℕ → ℕ)
    (hI : ∀ c₀ k c c', I c₀ k c → (∀ a, a ≠ rn → c'.mem a = c.mem a) → c'.coins = c.coins →
      I c₀ k c')
    (hbody : ∀ c₀ k, k < n → Spec ω B
      (fun c => I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1)
      (fun c c' => I c₀ (k + 1) c' ∧ c'.mem rn = c.mem rn ∧ c'.mem r1 = 1 ∧
        c'.coins = c.coins ∧ c'.cost ≤ c.cost + C + D c₀ k)) :
    Spec ω (loopB rn r1 B) (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
      (fun c c' => I c n c' ∧ c'.mem rn = 0 ∧ c'.mem r1 = 1 ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (C + loopCost rn r1 n) + ∑ k ∈ Finset.range n, D c k +
          (adrLen rn + 3)) := by
  have hw := spec_while (ω := ω) (r := rn) (B := B.seq (Block.straight [Instr.sub rn rn r1]))
    (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
    (fun c₀ c => ∃ k ≤ n, I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1 ∧
      c.coins = c₀.coins ∧
      c.cost ≤ c₀.cost + k * (C + loopCost rn r1 n) + ∑ i ∈ Finset.range k, D c₀ i)
    (fun _ c => (c.mem rn).toNat)
    (fun c _ ⟨h1, h2, h3⟩ => ⟨0, Nat.zero_le _, h1, by simpa using h2, h3, rfl, by simp⟩)
    (by
      intro c₀ c _ ⟨k, hk, hIk, hrn, hr1, hco, hcost⟩ hpos
      have hkn : k < n := by
        rw [hrn] at hpos; have : 0 < n - k := by exact_mod_cast hpos
        omega
      refine (spec_seq (hbody c₀ k hkn)
        (spec_straight ω [Instr.sub rn rn r1] (by simp [Instr.NonJump]))
        (fun _ _ _ _ _ _ => trivial)).conseq ?_ ?_
      · intro c₁ _ hc₁
        subst hc₁
        exact ⟨hI c₀ k c _ hIk (fun _ _ => rfl) rfl, by simpa using hrn, by simpa using hr1⟩
      · intro c₁ c₂ _ _ hc₁ ⟨c', _, ⟨hI', hrn', hr1', hco', hcost'⟩, hc₂⟩
        subst hc₁ hc₂
        simp only [Config.tick_mem, Config.tick_coins, Config.tick_cost] at hrn' hco' hcost'
        have hm : ∀ a, a ≠ rn → ({ execs [Instr.sub rn rn r1] ω c' with pc := 0 }.tick 1).mem a =
            c'.mem a := by
          intro a ha; simp [execs, exec, Config.write, Function.update_of_ne ha]
        have hrn2 : ({ execs [Instr.sub rn rn r1] ω c' with pc := 0 }.tick 1).mem rn =
            ((n - (k + 1) : ℕ) : ℤ) := by
          simp [execs, exec, Config.write, hrn', hrn, hr1']; omega
        refine ⟨⟨k + 1, hkn, hI c₀ (k + 1) c' _ hI' hm (by simp [execs, exec, Config.write]),
          hrn2, ?_, ?_, ?_⟩, ?_⟩
        · rw [hm r1 (Ne.symm hr), hr1']
        · simp [execs, exec, Config.write, hco', hco]
        · simp only [execs, exec, Config.write, Config.tick_cost, hrn', hrn, hr1', wordLen_one]
          simp only [Config.tick_cost, testCost, hrn] at hcost'
          have hw1 : wordLen (((n - k : ℕ) : ℤ)) ≤ wordLen (n : ℤ) := wordLen_mono (by simp)
          have : loopCost rn r1 n = 3 * (adrLen rn + adrLen r1 + wordLen (n : ℤ)) + 5 := rfl
          have e : (k + 1) * (C + loopCost rn r1 n) = k * (C + loopCost rn r1 n) +
            (C + loopCost rn r1 n) := by ring
          rw [e, Finset.sum_range_succ]
          generalize ∑ i ∈ Finset.range k, D c₀ i = S at *
          generalize k * (C + loopCost rn r1 n) = Y at *
          omega
        · rw [hrn2, hrn]; simp; omega)
  refine hw.conseq (fun _ _ h => h) ?_
  intro c c' _ _ _ ⟨cf, _, ⟨k, hk, hIk, hrn, hr1, hco, hcost⟩, hle, hc'⟩
  subst hc'
  have hkn : k = n := by
    rw [hrn] at hle; have : n - k ≤ 0 := by exact_mod_cast hle
    omega
  subst hkn
  refine ⟨hI c k cf _ hIk (fun _ _ => rfl) rfl, by simpa using hrn, by simpa using hr1,
    by simpa using hco, ?_⟩
  simp only [Config.tick_cost, testCost, hrn, Nat.sub_self, Nat.cast_zero, wordLen_zero]
  generalize ∑ i ∈ Finset.range k, D c i = S at *
  generalize k * (C + loopCost rn r1 k) = Y at *
  omega

/-! ## Pointer copy loop
Registers: `0 = K` (destination step), `4 = 1`, `11` source pointer, `12` destination pointer,
`13` temporary, `14` counter, `15` source step. Copies `src + i·sa` to `dst + i·K` for `i < n`. -/

def pcopyIs : List Instr := [.load 13 11, .store 12 13, .add 11 11 15, .add 12 12 0]

def pcopy : Block := loopB 14 4 (Block.straight pcopyIs)

theorem pcopy_noRand : pcopy.NoRand :=
  loopB_noRand (Block.noRand_straight (by simp [pcopyIs]))

theorem pcopyIs_exec (ω : ℕ → Bool) (c : Config) (K pa pb sa : ℕ) (h0 : c.mem 0 = K)
    (h11 : c.mem 11 = pa) (h12 : c.mem 12 = pb) (h15 : c.mem 15 = sa)
    (hb : 32 ≤ pb) :
    (execs pcopyIs ω c).mem = Function.update (Function.update (Function.update
      (Function.update c.mem 13 (c.mem pa)) pb (c.mem pa)) 11 ((pa + sa : ℕ) : ℤ)) 12
        ((pb + K : ℕ) : ℤ) ∧
    (execs pcopyIs ω c).coins = c.coins ∧
    (execs pcopyIs ω c).cost ≤ c.cost + 100 + 2 * wordLen (pa : ℤ) + 2 * wordLen (pb : ℤ) +
      wordLen (sa : ℤ) + wordLen (K : ℤ) + 2 * wordLen (c.mem pa) := by
  have n13 : pb ≠ 13 := by omega
  have n11 : pb ≠ 11 := by omega
  have n15 : pb ≠ 15 := by omega
  have n12 : pb ≠ 12 := by omega
  have n0 : pb ≠ 0 := by omega
  simp only [pcopyIs, execs_cons, execs_nil, exec, Config.write, h11, Int.natAbs_natCast]
  simp only [Function.update_apply, show (12 : ℕ) ≠ 13 by decide, show (11 : ℕ) ≠ 13 by decide,
    show (15 : ℕ) ≠ 13 by decide, show (0 : ℕ) ≠ 13 by decide, show (12 : ℕ) ≠ 11 by decide,
    show (0 : ℕ) ≠ 11 by decide, show (0 : ℕ) ≠ 12 by decide, show (15 : ℕ) ≠ 11 by decide,
    show (11 : ℕ) ≠ 12 by decide, if_false, if_true, h12, Int.natAbs_natCast,
    if_neg n13.symm, if_neg n11.symm, if_neg n15.symm, if_neg n12.symm, if_neg n0.symm,
    h11, h15, h0, if_neg n13]
  refine ⟨by push_cast; rfl, trivial, ?_⟩
  · have a11 : adrLen 11 ≤ 6 := adrLen_le_6 (by norm_num)
    have a12 : adrLen 12 ≤ 6 := adrLen_le_6 (by norm_num)
    have a13 : adrLen 13 ≤ 6 := adrLen_le_6 (by norm_num)
    have a15 : adrLen 15 ≤ 6 := adrLen_le_6 (by norm_num)
    have a0 : adrLen 0 ≤ 6 := adrLen_le_6 (by norm_num)
    omega

def pcopyC (K src sa dst n : ℕ) : ℕ :=
  100 + 2 * wordLen ((src + n * sa : ℕ) : ℤ) + 2 * wordLen ((dst + n * K : ℕ) : ℤ) +
    wordLen (sa : ℤ) + wordLen (K : ℤ)

def PcI (K src sa dst : ℕ) (c₀ : Config) (k : ℕ) (c : Config) : Prop :=
  c.mem 0 = K ∧ c.mem 4 = 1 ∧ c.mem 15 = sa ∧ c.mem 11 = ((src + k * sa : ℕ) : ℤ) ∧
    c.mem 12 = ((dst + k * K : ℕ) : ℤ) ∧
    (∀ i < k, c.mem (dst + i * K) = c₀.mem (src + i * sa)) ∧
    (∀ a, a ≠ 11 → a ≠ 12 → a ≠ 13 → a ≠ 14 → (∀ i < k, a ≠ dst + i * K) → c.mem a = c₀.mem a)

theorem spec_pcopy (ω : ℕ → Bool) (K src sa dst n : ℕ) (hK : 1 ≤ K)
    (hd : 32 ≤ dst)
    (hs : ∀ i < n, src + i * sa ≠ 11 ∧ src + i * sa ≠ 12 ∧ src + i * sa ≠ 13 ∧
      src + i * sa ≠ 14)
    (hsd : ∀ i < n, ∀ i' < n, src + i * sa ≠ dst + i' * K) :
    Spec ω pcopy
      (fun c => c.mem 0 = K ∧ c.mem 4 = 1 ∧ c.mem 11 = src ∧ c.mem 12 = dst ∧ c.mem 14 = n ∧
        c.mem 15 = sa)
      (fun c c' => (∀ i < n, c'.mem (dst + i * K) = c.mem (src + i * sa)) ∧
        (∀ a, a ≠ 11 → a ≠ 12 → a ≠ 13 → a ≠ 14 → (∀ i < n, a ≠ dst + i * K) →
          c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (pcopyC K src sa dst n + loopCost 14 4 n) +
          ∑ k ∈ Finset.range n, 2 * wordLen (c.mem (src + k * sa)) + (adrLen 14 + 3)) := by
  have hL := spec_loopS (ω := ω) (rn := 14) (r1 := 4) (B := Block.straight pcopyIs) (by decide) n
    (PcI K src sa dst) (pcopyC K src sa dst n) (fun c₀ k => 2 * wordLen (c₀.mem (src + k * sa)))
    (by
      rintro c₀ k c c' ⟨h0, h4, h15, h11, h12, hcp, hfr⟩ hm _
      refine ⟨by rw [hm 0 (by decide), h0], by rw [hm 4 (by decide), h4],
        by rw [hm 15 (by decide), h15], by rw [hm 11 (by decide), h11],
        by rw [hm 12 (by decide), h12], fun i hi => ?_, fun a a1 a2 a3 a4 a5 => ?_⟩
      · rw [hm _ (by omega)]; exact hcp i hi
      · rw [hm a a4]; exact hfr a a1 a2 a3 a4 a5)
    (by
      intro c₀ k hk
      refine (spec_straight ω pcopyIs (by simp [pcopyIs, Instr.NonJump])).conseq
        (fun _ _ _ => trivial) ?_
      rintro c c' _ _ ⟨⟨h0, h4, h15, h11, h12, hcp, hfr⟩, h14, -⟩ rfl
      have hpb : 32 ≤ dst + k * K := by omega
      obtain ⟨M, Co, Cs⟩ := pcopyIs_exec ω c K (src + k * sa) (dst + k * K) sa h0 h11 h12 h15 hpb
      obtain ⟨s11, s12, s13, s14⟩ := hs k hk
      have hv : c.mem (src + k * sa) = c₀.mem (src + k * sa) :=
        hfr _ s11 s12 s13 s14 (fun i hi => hsd k hk i (by omega))
      have hinj : ∀ i < k, dst + i * K ≠ dst + k * K := fun i hi => by
        have : i * K < k * K := Nat.mul_lt_mul_of_pos_right hi (by omega)
        omega
      have kept : ∀ a, a ≠ 13 → a ≠ dst + k * K → a ≠ 11 → a ≠ 12 →
          (execs pcopyIs ω c).mem a = c.mem a := by
        intro a a1 a2 a3 a4
        rw [M, Function.update_of_ne a4, Function.update_of_ne a3, Function.update_of_ne a2,
          Function.update_of_ne a1]
      have n14 : (14 : ℕ) ≠ dst + k * K := by omega
      have n4 : (4 : ℕ) ≠ dst + k * K := by omega
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun a a1 a2 a3 a4 a5 => ?_⟩, ?_, ?_, ?_, ?_⟩
      · show (execs pcopyIs ω c).mem 0 = K
        rw [kept 0 (by decide) (by omega) (by decide) (by decide), h0]
      · show (execs pcopyIs ω c).mem 4 = 1
        rw [kept 4 (by decide) n4 (by decide) (by decide), h4]
      · show (execs pcopyIs ω c).mem 15 = sa
        rw [kept 15 (by decide) (by omega) (by decide) (by decide), h15]
      · show (execs pcopyIs ω c).mem 11 = _
        rw [M, Function.update_of_ne (by decide), Function.update_self]; congr 1; ring
      · show (execs pcopyIs ω c).mem 12 = _
        rw [M, Function.update_self]; congr 1; ring
      · show (execs pcopyIs ω c).mem _ = _
        rcases Nat.lt_or_ge i k with hik | hik
        · rw [kept _ (by omega) (hinj i hik) (by omega) (by omega)]; exact hcp i hik
        · have hik' : i = k := by omega
          subst hik'
          rw [M, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self, hv]
      · show (execs pcopyIs ω c).mem a = _
        rw [kept a a3 (a5 k (by omega)) a1 a2]
        exact hfr a a1 a2 a3 a4 (fun i hi => a5 i (by omega))
      · show (execs pcopyIs ω c).mem 14 = c.mem 14
        exact kept 14 (by decide) n14 (by decide) (by decide)
      · show (execs pcopyIs ω c).mem 4 = 1
        rw [kept 4 (by decide) n4 (by decide) (by decide), h4]
      · exact Co
      · show (execs pcopyIs ω c).cost ≤ _
        have w1 : wordLen ((src + k * sa : ℕ) : ℤ) ≤ wordLen ((src + n * sa : ℕ) : ℤ) :=
          wl_nat_le (by have := Nat.mul_le_mul_right sa hk.le; omega)
        have w2 : wordLen ((dst + k * K : ℕ) : ℤ) ≤ wordLen ((dst + n * K : ℕ) : ℤ) :=
          wl_nat_le (by have := Nat.mul_le_mul_right K hk.le; omega)
        rw [← hv]; unfold pcopyC; omega)
  refine (hL.conseq ?_ ?_)
  · rintro c _ ⟨h0, h4, h11, h12, h14, h15⟩
    exact ⟨⟨h0, h4, h15, by simpa using h11, by simpa using h12, fun i hi => absurd hi (by omega),
      fun a _ _ _ _ _ => rfl⟩, h14, h4⟩
  · rintro c c' _ _ _ ⟨⟨-, -, -, -, -, hcp, hfr⟩, -, -, hco, hcost⟩
    exact ⟨hcp, hfr, hco, hcost⟩

theorem frameAddr_mod {K t : ℕ} (i : ℕ) (ht : t < K) : frameAddr K t i % K = t := by
  unfold frameAddr; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]

theorem frameAddr_div {K t : ℕ} (i : ℕ) (ht : t < K) : frameAddr K t i / K = i + 1 := by
  unfold frameAddr
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht]; simp

theorem frameAddr_eq_iff {K t t' i i' : ℕ} (ht : t < K) (ht' : t' < K) :
    frameAddr K t i = frameAddr K t' i' ↔ t = t' ∧ i = i' := by
  constructor
  · intro h
    have h1 := frameAddr_mod i ht
    have h2 := frameAddr_div i ht
    rw [h, frameAddr_mod i' ht'] at h1
    rw [h, frameAddr_div i' ht'] at h2
    omega
  · rintro ⟨rfl, rfl⟩; rfl

end PIPE
end SubsetSumPartialMatch.SubsetSum


