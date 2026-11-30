-- Prove2me | Definitions.hex_c6.hex_59.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Util
-- name    : SubsetSumPartialMatch_SubsetSum_RAMLib_Util
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:58:08.198311+00:00
-- url     : https://prove2.me/theorems/c659157b-d7f6-4e56-9af9-b1839eda0424
-- title:
--   RAM library IV: counted loops, stored lists and copying
-- statement:
--   Counted loops, list storage and block copying for the logarithmic-cost RAM.
--
--   **Counted loop.** For cells $r_n \ne r_1$ and a block $B$, `Block.forDown rn r1 B` is the loop
--   $$\textbf{while } \mathrm{mem}[r_n] > 0 \textbf{ do } \big(B;\ \mathrm{mem}[r_n] := \mathrm{mem}[r_n] - \mathrm{mem}[r_1]\big).$$
--   Let $I(c_0,k,c)$ describe the state after $k$ runs of $B$ started from $c_0$, where $I$ does not depend on the counter cell, the charged cost or the program counter. Suppose that for every $k<n$, a run of $B$ from a state with $I(c_0,k,\cdot)$, counter $n-k$ and $\mathrm{mem}[r_1]=1$ establishes $I(c_0,k+1,\cdot)$, leaves the counter and $\mathrm{mem}[r_1]$ unchanged, uses no coins and costs at most $C$. Then, started with counter $n$, $\mathrm{mem}[r_1]=1$ and $I(c_0,0,c_0)$, the loop ends with $I(c_0,n,\cdot)$, counter $0$, the same coins, and charged cost at most
--   $$n\,\big(C + 3(\lambda(r_n)+\lambda(r_1)+\lambda(n)) + 5\big) + \lambda(r_n) + 3,$$
--   where $\lambda$ denotes bit length.
--
--   **Lists in memory.** A list $l$ is stored at address $a$ of a memory $m$ (`ListAt m a l`) if $m(a+i) = l_i$ for all $i<|l|$. The input of a run is stored at address $1$ of the initial memory, and a configuration whose cell $0$ holds $|l|$ and which stores $l$ at address $1$ has output $l$ (and conversely).
--
--   **Copying.** `copyBlock ra rb rt rn r1` copies $n = \mathrm{mem}[r_n]$ consecutive cells from address $\mathrm{src} = \mathrm{mem}[r_a]$ to address $\mathrm{dst} = \mathrm{mem}[r_b]$. If the five registers are distinct and lie outside both regions and the two regions are disjoint, then afterwards $\mathrm{mem}'(\mathrm{dst}+i) = \mathrm{mem}(\mathrm{src}+i)$ for $i<n$, every other cell except $r_a, r_b, r_t, r_n$ is unchanged, and if every copied word has bit length at most $V$ the charged cost is at most $n\,(\mathrm{copyCost} + \mathrm{forCost}) + \lambda(r_n)+3$ with
--   $$\mathrm{copyCost} = 3\big(\lambda(r_a)+\lambda(r_b)+\lambda(r_t)+\lambda(r_1)+\lambda(\mathrm{src}+n)+\lambda(\mathrm{dst}+n)+V\big)+8 .$$
--
--   These blocks are the basic data-movement tools for algorithms written as structured RAM programs, e.g. to move the output of a black-box subroutine into place.
-- source:
--   Library for the logarithmic-cost random access machine defined in the platform definition SubsetSumPartialMatch_SubsetSum_RAM (mission 'Subset Sum via Partial Match'). Cost model: S. A. Cook and R. A. Reckhow, Time bounded random access machines, J. Comput. System Sci. 7 (1973) 354-375, Section 2 (logarithmic cost criterion); Hoare-style program reasoning after C. A. R. Hoare, An axiomatic basis for computer programming, CACM 12 (1969) 576-580.

import Mathlib
import Definitions.hex_14.hex_82.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Growth

/-!
# RAM library, part 4: counted loops and list copying

`Block.forDown rn r1 B` runs `B` exactly `n` times, where `n` is the initial content of the
counter cell `rn` (decremented by the content `1` of cell `r1` after every run of `B`).
`copyBlock` copies `n` consecutive cells from address `src` to address `dst`.
-/

namespace SubsetSumPartialMatch.SubsetSum

/-- Counted loop: `while mem[rn] > 0 do (B; mem[rn] := mem[rn] - mem[r1])`. -/
def Block.forDown (rn r1 : ℕ) (B : Block) : Block :=
  Block.while rn (B.seq (Block.straight [Instr.sub rn rn r1]))

theorem Block.NoRand.forDown {rn r1 : ℕ} {B : Block} (h : B.NoRand) :
    (Block.forDown rn r1 B).NoRand :=
  (h.seq (Block.noRand_straight (by simp))).while

/-- Overhead per iteration of `forDown` besides the body. -/
def forCost (rn r1 n : ℕ) : ℕ := 3 * (adrLen rn + adrLen r1 + wordLen (n : ℤ)) + 5

/-- **Counted loop.** `I c₀ k c` describes the state after `k` runs of the body, started from
`c₀`; it must not depend on the counter cell, the cost or the program counter. If each run of
the body (with `k < n` runs done, the counter at `n - k` and `mem[r1] = 1`) establishes
`I c₀ (k+1)`, leaves the counter and `mem[r1]` alone and costs at most `C`, then the loop
establishes `I c₀ n`, ends with counter `0`, and costs at most `n (C + forCost) + adrLen rn + 3`. -/
theorem spec_forDown {ω : ℕ → Bool} {rn r1 : ℕ} {B : Block} (hr : rn ≠ r1) (n : ℕ)
    (I : Config → ℕ → Config → Prop) (C : ℕ)
    (hI : ∀ c₀ k c c', I c₀ k c → (∀ a, a ≠ rn → c'.mem a = c.mem a) → c'.coins = c.coins →
      I c₀ k c')
    (hbody : ∀ c₀ k, k < n → Spec ω B
      (fun c => I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1)
      (fun c c' => I c₀ (k + 1) c' ∧ c'.mem rn = c.mem rn ∧ c'.mem r1 = 1 ∧
        c'.coins = c.coins ∧ c'.cost ≤ c.cost + C)) :
    Spec ω (Block.forDown rn r1 B) (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
      (fun c c' => I c n c' ∧ c'.mem rn = 0 ∧ c'.mem r1 = 1 ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (C + forCost rn r1 n) + (adrLen rn + 3)) := by
  have hw := spec_while (ω := ω) (r := rn) (B := B.seq (Block.straight [Instr.sub rn rn r1]))
    (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
    (fun c₀ c => ∃ k ≤ n, I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1 ∧
      c.coins = c₀.coins ∧ c.cost ≤ c₀.cost + k * (C + forCost rn r1 n))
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
          have : forCost rn r1 n = 3 * (adrLen rn + adrLen r1 + wordLen (n : ℤ)) + 5 := rfl
          have e : (k + 1) * (C + forCost rn r1 n) = k * (C + forCost rn r1 n) +
            (C + forCost rn r1 n) := by ring
          rw [e]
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
  omega

/-! ## Copying a block of cells -/

/-- Body of the copy loop: `rt := mem[mem[ra]]; mem[mem[rb]] := rt; ra += 1; rb += 1`. -/
def copyBody (ra rb rt r1 : ℕ) : List Instr :=
  [Instr.load rt ra, Instr.store rb rt, Instr.add ra ra r1, Instr.add rb rb r1]

/-- Copy `mem[rn]` cells from address `mem[ra]` to address `mem[rb]` (counter `rn`, `mem[r1] = 1`,
temporary `rt`). -/
def copyBlock (ra rb rt rn r1 : ℕ) : Block :=
  Block.forDown rn r1 (Block.straight (copyBody ra rb rt r1))

theorem copyBlock_noRand (ra rb rt rn r1 : ℕ) : (copyBlock ra rb rt rn r1).NoRand :=
  Block.NoRand.forDown (Block.noRand_straight (by simp [copyBody]))

/-- Admissible registers and regions for copying `n` cells from `src` to `dst`: five distinct
registers outside both regions, and disjoint regions. -/
def CopyOK (ra rb rt rn r1 src dst n : ℕ) : Prop :=
  (ra ≠ rb ∧ ra ≠ rt ∧ ra ≠ rn ∧ ra ≠ r1 ∧ rb ≠ rt ∧ rb ≠ rn ∧ rb ≠ r1 ∧ rt ≠ rn ∧ rt ≠ r1 ∧
    rn ≠ r1) ∧
  (∀ r, (r = ra ∨ r = rb ∨ r = rt ∨ r = rn ∨ r = r1) →
    (r < src ∨ src + n ≤ r) ∧ (r < dst ∨ dst + n ≤ r)) ∧
  (src + n ≤ dst ∨ dst + n ≤ src)

/-- Per-iteration cost bound of the copy body. -/
def copyCost (ra rb rt r1 src dst n V : ℕ) : ℕ :=
  3 * (adrLen ra + adrLen rb + adrLen rt + adrLen r1 + wordLen ((src + n : ℕ) : ℤ) +
    wordLen ((dst + n : ℕ) : ℤ) + V) + 8

theorem out_ne {r a n i : ℕ} (h : r < a ∨ a + n ≤ r) (hi : i < n) : a + i ≠ r := by omega

theorem out_shift {a d k : ℕ} (ha : a < d ∨ d + (k + 1) ≤ a) : a ≠ d + k ∧ (a < d ∨ d + k ≤ a) := by
  omega

theorem disj_shift {s d n k : ℕ} (h : s + n ≤ d ∨ d + n ≤ s) (hk : k < n) :
    s + k < d ∨ d + k ≤ s + k := by omega

theorem add_ne_add_of_lt {d i k : ℕ} (h : i < k) : d + i ≠ d + k := by omega

/-- **Copy.** Copies cells `src, …, src+n-1` to `dst, …, dst+n-1` (regions disjoint, registers
outside them). Afterwards only the registers `ra rb rt rn` and the destination cells have changed.
If every copied word has bit length at most `V`, the cost is at most
`n (copyCost + forCost) + adrLen rn + 3`. -/
theorem spec_copyBlock (ω : ℕ → Bool) {ra rb rt rn r1 src dst n V : ℕ}
    (h : CopyOK ra rb rt rn r1 src dst n) :
    Spec ω (copyBlock ra rb rt rn r1)
      (fun c => c.mem ra = src ∧ c.mem rb = dst ∧ c.mem rn = n ∧ c.mem r1 = 1 ∧
        ∀ i < n, wordLen (c.mem (src + i)) ≤ V)
      (fun c c' => (∀ i < n, c'.mem (dst + i) = c.mem (src + i)) ∧
        (∀ a, a ≠ ra → a ≠ rb → a ≠ rt → a ≠ rn → (a < dst ∨ dst + n ≤ a) → c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (copyCost ra rb rt r1 src dst n V + forCost rn r1 n) +
          (adrLen rn + 3)) := by
  obtain ⟨⟨hab, hat, han, ha1, hbt, hbn, hb1, htn, ht1, hn1⟩, hreg, hdisj⟩ := h
  obtain ⟨hsa, hda⟩ := hreg ra (by simp)
  obtain ⟨hsb, hdb⟩ := hreg rb (by simp)
  obtain ⟨hst, hdt⟩ := hreg rt (by simp)
  obtain ⟨hsn, hdn⟩ := hreg rn (by simp)
  obtain ⟨hs1, hd1⟩ := hreg r1 (by simp)
  let I : Config → ℕ → Config → Prop := fun c₀ k c => k ≤ n ∧
    c.mem ra = ((src + k : ℕ) : ℤ) ∧ c.mem rb = ((dst + k : ℕ) : ℤ) ∧
    (∀ i < n, wordLen (c₀.mem (src + i)) ≤ V) ∧
    (∀ i < k, c.mem (dst + i) = c₀.mem (src + i)) ∧
    (∀ a, a ≠ ra → a ≠ rb → a ≠ rt → a ≠ rn → (a < dst ∨ dst + k ≤ a) → c.mem a = c₀.mem a)
  have hf := spec_forDown (ω := ω) (B := Block.straight (copyBody ra rb rt r1)) hn1 n I
    (copyCost ra rb rt r1 src dst n V)
    (by
      rintro c₀ k c c' ⟨h0, h1, h2, h3, h4, h5⟩ hm _
      refine ⟨h0, by rw [hm ra han, h1], by rw [hm rb hbn, h2], h3, fun i hi => ?_,
        fun a h1' h2' h3' h4' h5' => by rw [hm a h4', h5 a h1' h2' h3' h4' h5']⟩
      rw [hm _ (out_ne hdn (lt_of_lt_of_le hi h0)), h4 i hi])
    (by
      intro c₀ k hk
      refine (spec_straight ω _ (by simp [copyBody, Instr.NonJump])).conseq
        (fun _ _ _ => trivial) ?_
      rintro c c' _ _ ⟨⟨_, hra, hrb, hV, hcp, hfr⟩, hrn, hr1⟩ rfl
      have hv : c.mem (src + k) = c₀.mem (src + k) :=
        hfr _ (out_ne hsa hk) (out_ne hsb hk) (out_ne hst hk) (out_ne hsn hk)
          (disj_shift hdisj hk)
      have nad : ra ≠ dst + k := (out_ne hda hk).symm
      have n1d : r1 ≠ dst + k := (out_ne hd1 hk).symm
      have nbd : rb ≠ dst + k := (out_ne hdb hk).symm
      have nnd : rn ≠ dst + k := (out_ne hdn hk).symm
      have hdi : ∀ i < k, dst + i ≠ rb ∧ dst + i ≠ ra ∧ dst + i ≠ dst + k ∧ dst + i ≠ rt :=
        fun i hi => ⟨out_ne hdb (hi.trans hk), out_ne hda (hi.trans hk), add_ne_add_of_lt hi,
          out_ne hdt (hi.trans hk)⟩
      have hdk : dst + k ≠ rb ∧ dst + k ≠ ra := ⟨out_ne hdb hk, out_ne hda hk⟩
      have hfa : ∀ a, (a < dst ∨ dst + (k + 1) ≤ a) → a ≠ dst + k ∧ (a < dst ∨ dst + k ≤ a) :=
        fun a ha => out_shift ha
      have hwsrc : wordLen ((src + k : ℕ) : ℤ) ≤ wordLen ((src + n : ℕ) : ℤ) :=
        wordLen_mono (by simp only [Int.natAbs_natCast]; exact Nat.add_le_add_left hk.le _)
      have hwdst : wordLen ((dst + k : ℕ) : ℤ) ≤ wordLen ((dst + n : ℕ) : ℤ) :=
        wordLen_mono (by simp only [Int.natAbs_natCast]; exact Nat.add_le_add_left hk.le _)
      have hk1 : k + 1 ≤ n := hk
      set v := c.mem (src + k) with hvdef
      set e1 := exec (Instr.load rt ra) ω c with he1
      have m1 : e1.mem = Function.update c.mem rt v := by
        simp only [he1, exec, Config.write, hra, Int.natAbs_natCast, v]
      have c1 : e1.cost = c.cost + (1 + adrLen rt + adrLen ra + wordLen ((src + k : ℕ) : ℤ) +
          wordLen v) := by simp only [he1, exec, Config.write, hra, Int.natAbs_natCast, v]
      have k1 : e1.coins = c.coins := by simp [he1, exec, Config.write]
      have r1b : e1.mem rb = ((dst + k : ℕ) : ℤ) := by rw [m1, Function.update_of_ne hbt, hrb]
      have r1t : e1.mem rt = v := by rw [m1, Function.update_self]
      set e2 := exec (Instr.store rb rt) ω e1 with he2
      have m2 : e2.mem = Function.update e1.mem (dst + k) v := by
        simp only [he2, exec, Config.write, r1b, r1t, Int.natAbs_natCast]
      have c2 : e2.cost = e1.cost + (1 + adrLen rb + adrLen rt + wordLen ((dst + k : ℕ) : ℤ) +
          wordLen v) := by
        simp only [he2, exec, Config.write, r1b, r1t, Int.natAbs_natCast]
      have k2 : e2.coins = e1.coins := by simp [he2, exec, Config.write]
      have r2a : e2.mem ra = ((src + k : ℕ) : ℤ) := by
        rw [m2, Function.update_of_ne nad, m1, Function.update_of_ne hat, hra]
      have r21 : e2.mem r1 = 1 := by
        rw [m2, Function.update_of_ne n1d, m1,
          Function.update_of_ne ht1.symm, hr1]
      set e3 := exec (Instr.add ra ra r1) ω e2 with he3
      have m3 : e3.mem = Function.update e2.mem ra (((src + k : ℕ) : ℤ) + 1) := by
        simp only [he3, exec, Config.write, r2a, r21]
      have c3 : e3.cost = e2.cost + (1 + adrLen ra + adrLen ra + adrLen r1 +
          wordLen ((src + k : ℕ) : ℤ) + 2) := by
        simp only [he3, exec, Config.write, r2a, r21, wordLen_one]
      have k3 : e3.coins = e2.coins := by simp [he3, exec, Config.write]
      have r3b : e3.mem rb = ((dst + k : ℕ) : ℤ) := by
        rw [m3, Function.update_of_ne hab.symm, m2, Function.update_of_ne nbd,
          r1b]
      have r31 : e3.mem r1 = 1 := by rw [m3, Function.update_of_ne ha1.symm, r21]
      set e4 := exec (Instr.add rb rb r1) ω e3 with he4
      have m4 : e4.mem = Function.update e3.mem rb (((dst + k : ℕ) : ℤ) + 1) := by
        simp only [he4, exec, Config.write, r3b, r31]
      have c4 : e4.cost = e3.cost + (1 + adrLen rb + adrLen rb + adrLen r1 +
          wordLen ((dst + k : ℕ) : ℤ) + 2) := by
        simp only [he4, exec, Config.write, r3b, r31, wordLen_one]
      have k4 : e4.coins = e3.coins := by simp [he4, exec, Config.write]
      have E : execs (copyBody ra rb rt r1) ω c = e4 := rfl
      have hmem : ∀ a, e4.mem a = if a = rb then ((dst + k : ℕ) : ℤ) + 1 else
          if a = ra then ((src + k : ℕ) : ℤ) + 1 else if a = dst + k then v else
          if a = rt then v else c.mem a := by
        intro a
        rw [m4, m3, m2, m1]
        simp only [Function.update_apply]
      dsimp only
      rw [E]
      refine ⟨⟨hk1, ?_, ?_, hV, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [hmem, if_neg hab, if_pos rfl]; push_cast; ring
      · rw [hmem, if_pos rfl]; push_cast; ring
      · intro i hi
        rw [hmem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · obtain ⟨q1, q2, q3, q4⟩ := hdi i hi
          rw [if_neg q1, if_neg q2, if_neg q3, if_neg q4]
          exact hcp i hi
        · subst hi
          rw [if_neg hdk.1, if_neg hdk.2, if_pos rfl, hv]
      · intro a h1 h2 h3 h4 h5
        obtain ⟨q1, q2⟩ := hfa a h5
        rw [hmem, if_neg h2, if_neg h1, if_neg q1, if_neg h3]
        exact hfr a h1 h2 h3 h4 q2
      · rw [hmem, if_neg hbn.symm, if_neg han.symm, if_neg nnd,
          if_neg htn.symm]
      · rw [hmem, if_neg hb1.symm, if_neg ha1.symm, if_neg n1d,
          if_neg ht1.symm, hr1]
      · rw [k4, k3, k2, k1]
      · rw [c4, c3, c2, c1]
        have w3 : wordLen v ≤ V := by rw [hv]; exact hV k hk
        unfold copyCost
        clear_value v e1 e2 e3 e4
        clear m1 m2 m3 m4 hmem E hdi hfa hfr hcp hreg hsa hda hsb hdb hst hdt hsn hdn hs1 hd1 hdisj
        omega)
  refine hf.conseq ?_ ?_
  · rintro c _ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨Nat.zero_le _, by simpa using h1, by simpa using h2, h5, fun i hi => absurd hi (by omega),
      fun _ _ _ _ _ _ => rfl⟩, h3, h4⟩
  · rintro c c' _ _ _ ⟨⟨_, _, _, _, hcp, hfr⟩, _, _, hco, hcost⟩
    exact ⟨hcp, hfr, hco, hcost⟩

/-! ## Lists stored in contiguous cells -/

/-- The list `l` is stored at addresses `a, a+1, …, a+|l|-1` of `m`. -/
def ListAt (m : ℕ → ℤ) (a : ℕ) (l : List ℤ) : Prop := ∀ i (h : i < l.length), m (a + i) = l[i]

/-- The input layout: the words of the input are stored from address `1`. -/
theorem listAt_initMem (inp : List ℤ) : ListAt (initMem inp) 1 inp := by
  intro i h
  rw [show 1 + i = i + 1 by omega]
  simp [initMem, List.getD_eq_getElem?_getD, h]

/-- The output of a configuration that stores `l` from address `1` with `|l|` at address `0`. -/
theorem outputOf_of_listAt {c : Config} {l : List ℤ} (h0 : c.mem 0 = l.length)
    (h : ListAt c.mem 1 l) : outputOf c = l := by
  unfold outputOf
  rw [h0, Int.toNat_natCast]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [show i + 1 = 1 + i by omega]
  exact h i h2

/-- The cells of a memory that stores the output `out` (inverse of `outputOf_of_listAt`). -/
theorem listAt_of_outputOf {c : Config} {out : List ℤ} (h : outputOf c = out) :
    (c.mem 0).toNat = out.length ∧ ListAt c.mem 1 out := by
  subst h
  refine ⟨by simp [outputOf], fun i hi => ?_⟩
  simp only [outputOf, List.getElem_map, List.getElem_range]
  rw [show 1 + i = i + 1 by omega]

/-- **Copy, list form.** If `l` is stored at `src`, then after `copyBlock` it is stored at `dst`. -/
theorem spec_copyBlock_list (ω : ℕ → Bool) {ra rb rt rn r1 src dst V : ℕ} {l : List ℤ}
    (h : CopyOK ra rb rt rn r1 src dst l.length) (hV : ∀ v ∈ l, wordLen v ≤ V) :
    Spec ω (copyBlock ra rb rt rn r1)
      (fun c => c.mem ra = src ∧ c.mem rb = dst ∧ c.mem rn = l.length ∧ c.mem r1 = 1 ∧
        ListAt c.mem src l)
      (fun c c' => ListAt c'.mem dst l ∧
        (∀ a, a ≠ ra → a ≠ rb → a ≠ rt → a ≠ rn → (a < dst ∨ dst + l.length ≤ a) →
          c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + l.length * (copyCost ra rb rt r1 src dst l.length V +
          forCost rn r1 l.length) + (adrLen rn + 3)) := by
  refine (spec_copyBlock ω (V := V) h).conseq ?_ ?_
  · rintro c _ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, fun i hi => by rw [h5 i hi]; exact hV _ (List.getElem_mem hi)⟩
  · rintro c c' _ _ ⟨_, _, _, _, h5⟩ ⟨hcp, hfr, hco, hcost⟩
    exact ⟨fun i hi => by rw [hcp i hi, h5 i hi], hfr, hco, hcost⟩

end SubsetSumPartialMatch.SubsetSum


