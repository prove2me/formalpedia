-- Prove2me | Definitions.hex_84.hex_4b.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_B
-- name    : SubsetSumPartialMatch_SubsetSum_C32Lib_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:42:03.453911+00:00
-- url     : https://prove2.me/theorems/844b16c6-0e24-41f4-aa5e-c36adb2c4956
-- title:
--   C32 library B: balancing stack, balanced tensor circuits, stack and fill blocks
-- statement:
--   Supporting library for Corollary 3.2 (uniform edge listing), following the balanced construction of Theorem 3.1. It contains: the balancing stack procedure and its invariants; the removal set $S(y)$ of a query and the position permutation $\sigma_S$; the circuit $C_n$, built from a base circuit $C^{(0)}$ for $P_{2c,1/2}$ by balanced tensoring, together with its correctness and an injective integer naming of its middle gates; and the RAM blocks that run the stack procedure and fill in block digits.
-- source:
--   Subset Sum via Partial Match, Corollary 3.2 and its proof, pp. 17-18 (balanced construction of Theorem 3.1)

import Mathlib
import Definitions.hex_48.hex_97.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_A
import Definitions.hex_49.hex_12.Def_SubsetSumPartialMatch_SubsetSum_Circuit


namespace SubsetSumPartialMatch.SubsetSum.BalanceStack

/-- State of the stack procedure: the stack (top first), the output list (blocks concatenated in
order of removal), and the number of removed blocks. -/
structure St where
  stack : List ℕ
  out : List ℕ
  nb : ℕ

def init : St := ⟨[], [], 0⟩

/-- Push position `i`; if `b`, remove the top `k` entries as the next block. -/
def pushStep (k : ℕ) (s : St) (i : ℕ) (b : Bool) : St :=
  if b then ⟨(i :: s.stack).drop k, s.out ++ (i :: s.stack).take k, s.nb + 1⟩
  else ⟨i :: s.stack, s.out, s.nb⟩

/-- The stack procedure driven by a removal predicate `R` (the left side's view). -/
def runWith (k : ℕ) (R : ℕ → Bool) : ℕ → St
  | 0 => init
  | i + 1 => pushStep k (runWith k R i) i (R i)

/-- The top `k` stack entries contain exactly `k/2` wildcards. -/
def topBal (k : ℕ) (w : ℕ → Bool) (st : List ℕ) : Bool :=
  decide (k ≤ st.length) && decide ((st.take k).countP w = k / 2)

/-- The stack procedure driven by a query's wildcard predicate `w` (the right side's view). -/
def runQ (k : ℕ) (w : ℕ → Bool) : ℕ → St
  | 0 => init
  | i + 1 => pushStep k (runQ k w i) i (topBal k w (i :: (runQ k w i).stack))

/-- The removal positions chosen by the query-driven procedure. -/
def removals (k : ℕ) (w : ℕ → Bool) (i : ℕ) : Bool := topBal k w (i :: (runQ k w i).stack)

theorem runQ_eq_runWith (k : ℕ) (w : ℕ → Bool) : ∀ i, runQ k w i = runWith k (removals k w) i
  | 0 => rfl
  | i + 1 => by
    show pushStep k (runQ k w i) i (removals k w i) =
      pushStep k (runWith k (removals k w) i) i (removals k w i)
    rw [runQ_eq_runWith k w i]

theorem runWith_congr (k : ℕ) (R R' : ℕ → Bool) :
    ∀ i, (∀ j < i, R j = R' j) → runWith k R i = runWith k R' i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [runWith]
    rw [runWith_congr k R R' i (fun j hj => h j (by omega)), h i (by omega)]

theorem runQ_nb (k : ℕ) (w : ℕ → Bool) :
    ∀ i, (runQ k w i).nb = ∑ j ∈ Finset.range i, if removals k w j then 1 else 0
  | 0 => rfl
  | i + 1 => by
    rw [Finset.sum_range_succ, ← runQ_nb k w i]
    show (pushStep k (runQ k w i) i (removals k w i)).nb = _
    unfold pushStep; split_ifs with h <;> simp

/-- Prefix count of wildcards in the top `t` stack entries. -/
def pc (w : ℕ → Bool) (l : List ℕ) (t : ℕ) : ℕ := (l.take t).countP w

theorem pc_zero (w : ℕ → Bool) (l : List ℕ) : pc w l 0 = 0 := by simp [pc]

theorem pc_add (w : ℕ → Bool) (l : List ℕ) (a t : ℕ) :
    pc w l (a + t) = pc w l a + pc w (l.drop a) t := by
  simp [pc, List.take_add, List.countP_append]

theorem pc_succ (w : ℕ → Bool) (l : List ℕ) (t : ℕ) :
    pc w l t ≤ pc w l (t + 1) ∧ pc w l (t + 1) ≤ pc w l t + 1 := by
  have := pc_add w l t 1
  have h1 : pc w (l.drop t) 1 ≤ 1 := by
    unfold pc
    exact (List.countP_le_length).trans (by simp)
  omega

theorem pc_cons_succ (w : ℕ → Bool) (i : ℕ) (l : List ℕ) (t : ℕ) :
    pc w (i :: l) (t + 1) = pc w l t + (if w i then 1 else 0) := by
  simp [pc, List.countP_cons]

theorem pc_length (w : ℕ → Bool) (l : List ℕ) : pc w l l.length = l.countP w := by
  simp [pc]

/-- Invariant of the query-driven procedure after `i` steps. -/
def Inv (k : ℕ) (w : ℕ → Bool) (i : ℕ) (s : St) : Prop :=
  (s.stack ++ s.out).Perm (List.range i) ∧
  s.out.length = k * s.nb ∧
  s.out.countP w = k / 2 * s.nb ∧
  (∀ j < s.nb, ((s.out.drop (k * j)).take k).countP w = k / 2) ∧
  (∀ j, j + k ≤ s.stack.length → pc w s.stack (j + k) ≠ pc w s.stack j + k / 2)

theorem inv_runQ (k : ℕ) (hk : 1 ≤ k) (w : ℕ → Bool) : ∀ i, Inv k w i (runQ k w i)
  | 0 => by
    refine ⟨by simp [runQ, init], by simp [runQ, init], by simp [runQ, init],
      by simp [runQ, init], ?_⟩
    intro j hj; simp [runQ, init] at hj; omega
  | i + 1 => by
    obtain ⟨hP, hL, hC, hB, hW⟩ := inv_runQ k hk w i
    set s := runQ k w i with hs
    show Inv k w (i + 1) (pushStep k s i (topBal k w (i :: s.stack)))
    set st := i :: s.stack with hst
    -- windows of `st` at positions ≥ 1 are old windows
    have W1 : ∀ j, 1 ≤ j → j + k ≤ st.length → pc w st (j + k) ≠ pc w st j + k / 2 := by
      intro j hj1 hjk
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e1 : pc w st (j' + 1 + k) = pc w s.stack (j' + k) + (if w i then 1 else 0) := by
        rw [show j' + 1 + k = (j' + k) + 1 by omega, hst, pc_cons_succ]
      have e2 : pc w st (j' + 1) = pc w s.stack j' + (if w i then 1 else 0) := by
        rw [hst, pc_cons_succ]
      have := hW j' (by simp [hst] at hjk; omega)
      rw [e1, e2]; omega
    have hperm0 : (st ++ s.out).Perm (List.range (i + 1)) := by
      rw [List.range_succ, hst, List.cons_append]
      exact (List.Perm.cons i hP).trans (List.perm_append_singleton i (List.range i)).symm
    unfold pushStep
    rw [← hst]
    split_ifs with hb
    · -- removal
      simp only [topBal, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨hkl, hcnt⟩ := hb
      have hlt : (st.take k).length = k := by simp [List.length_take]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have : (st.drop k ++ (s.out ++ st.take k)).Perm (st ++ s.out) := by
          rw [← List.append_assoc]
          refine (List.perm_append_comm).trans ?_
          rw [← List.append_assoc, List.take_append_drop]
        exact this.trans hperm0
      · simp only [List.length_append, hlt, hL]; ring
      · simp only [List.countP_append, hC, hcnt]; ring
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · have h1 : k * j ≤ s.out.length := by rw [hL]; exact Nat.mul_le_mul_left k hj.le
          rw [List.drop_append_of_le_length h1, List.take_append_of_le_length]
          · exact hB j hj
          · simp [hL]
            have : k * (j + 1) ≤ k * s.nb := Nat.mul_le_mul_left k hj
            rw [Nat.mul_succ] at this; omega
        · subst hj
          rw [List.drop_append_of_le_length (by rw [hL])]
          rw [show k * s.nb = s.out.length by rw [hL], List.drop_length, List.nil_append]
          rw [List.take_take, min_self, hcnt]
      · intro j hj
        simp only [List.length_drop] at hj
        intro heq
        have a1 := pc_add w st k (j + k)
        have a2 := pc_add w st k j
        have := W1 (k + j) (by omega) (by omega)
        apply this
        rw [show k + j + k = k + (j + k) by omega, a1, a2, heq]; ring
    · refine ⟨hperm0, hL, hC, hB, ?_⟩
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [topBal, Bool.and_eq_true, decide_eq_true_eq, not_and] at hb
        rw [pc_zero, zero_add, zero_add]
        exact hb (by simpa using hj)
      · exact W1 j hj0 hj

/-- Discrete intermediate value argument: a list of length `k m` (`m ≥ 1`, `k = 2c`) with exactly
`c m` wildcards has a window of `k` consecutive entries with exactly `c` wildcards. -/
theorem window_exists (w : ℕ → Bool) (l : List ℕ) (c m : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hlen : l.length = 2 * c * m) (hcnt : l.countP w = c * m) :
    ∃ j, j + 2 * c ≤ l.length ∧ pc w l (j + 2 * c) = pc w l j + 2 * c / 2 := by
  by_contra hne
  push Not at hne
  set k := 2 * c with hk
  have hk2 : k / 2 = c := by omega
  let g : ℕ → ℤ := fun j => (pc w l (j + k) : ℤ) - pc w l j - c
  have gne : ∀ j, j + k ≤ l.length → g j ≠ 0 := by
    intro j hj h0; apply hne j hj; simp only [g] at h0; rw [hk2]; omega
  have gstep : ∀ j, g (j + 1) ≤ g j + 1 ∧ g j ≤ g (j + 1) + 1 := by
    intro j
    have a := pc_succ w l j
    have b := pc_succ w l (j + k)
    simp only [g, show j + 1 + k = j + k + 1 by omega]
    omega
  have neg : g 0 < 0 → ∀ j, j + k ≤ l.length → g j < 0 := by
    intro h0 j
    induction j with
    | zero => intro; exact h0
    | succ j ih =>
      intro hj
      have := ih (by omega); have := (gstep j).1; have := gne (j + 1) hj
      omega
  have pos : 0 < g 0 → ∀ j, j + k ≤ l.length → 0 < g j := by
    intro h0 j
    induction j with
    | zero => intro; exact h0
    | succ j ih =>
      intro hj
      have := ih (by omega); have := (gstep j).2; have := gne (j + 1) hj
      omega
  -- telescoping over the blocks
  have tele : ∑ i ∈ Finset.range m, g (k * i) = 0 := by
    have : ∀ i, g (k * i) = ((pc w l (k * (i + 1)) : ℤ) - pc w l (k * i)) - c := by
      intro i; simp only [g]; rw [show k * (i + 1) = k * i + k by ring]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => (pc w l (k * i) : ℤ))]
    rw [show k * m = l.length by rw [hlen]]
    simp [pc_length, pc_zero, hcnt]; ring
  have blk : ∀ i ∈ Finset.range m, k * i + k ≤ l.length := by
    intro i hi; simp at hi
    rw [hlen]
    have : k * (i + 1) ≤ k * m := Nat.mul_le_mul_left k hi
    linarith [show k * (i + 1) = k * i + k by ring]
  rcases lt_trichotomy (g 0) 0 with h | h | h
  · have : ∑ i ∈ Finset.range m, g (k * i) < 0 := by
      apply Finset.sum_neg (fun i hi => neg h _ (blk i hi))
      exact ⟨0, by simp; omega⟩
    omega
  · exact gne 0 (by rw [hlen]; nlinarith) h
  · have : 0 < ∑ i ∈ Finset.range m, g (k * i) := by
      apply Finset.sum_pos (fun i hi => pos h _ (blk i hi))
      exact ⟨0, by simp; omega⟩
    omega

/-- The query-driven procedure empties its stack after `2 c d` steps, removing exactly `d` blocks,
when exactly `c d` of the positions `0, …, 2cd - 1` are wildcards. -/
theorem runQ_final (w : ℕ → Bool) (c d : ℕ) (hc : 1 ≤ c)
    (hcnt : (List.range (2 * c * d)).countP w = c * d) :
    (runQ (2 * c) w (2 * c * d)).stack = [] ∧ (runQ (2 * c) w (2 * c * d)).nb = d := by
  obtain ⟨hP, hL, hC, hB, hW⟩ := inv_runQ (2 * c) (by omega) w (2 * c * d)
  set s := runQ (2 * c) w (2 * c * d)
  have hlen := hP.length_eq
  have hcp := hP.countP_eq w
  simp only [List.length_append, List.length_range, List.countP_append] at hlen hcp
  rw [hcnt] at hcp
  have hk2 : 2 * c / 2 = c := by omega
  rw [hk2] at hC hW
  have hnb : s.nb ≤ d := by
    by_contra h; push Not at h
    have : 2 * c * (d + 1) ≤ 2 * c * s.nb := Nat.mul_le_mul_left _ h
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m, d = s.nb + m := ⟨d - s.nb, by omega⟩
  have hsl : s.stack.length = 2 * c * m := by
    rw [hm] at hlen; rw [hL] at hlen; nlinarith
  have hsc : s.stack.countP w = c * m := by
    rw [hm] at hcp; rw [hC] at hcp; nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ⟨List.length_eq_zero_iff.mp (by simpa using hsl), by omega⟩
  · exfalso
    obtain ⟨j, hj, heq⟩ := window_exists w s.stack c m hc hm0 hsl hsc
    rw [hk2] at heq
    exact hW j hj heq

end SubsetSumPartialMatch.SubsetSum.BalanceStack

namespace SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem countP_range_eq_sum (p : ℕ → Bool) :
    ∀ N, (List.range N).countP p = ∑ i ∈ Finset.range N, if p i then 1 else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.countP_append, Finset.sum_range_succ, countP_range_eq_sum p N]
    cases h : p N <;> simp [h]

theorem countP_eq_card (p : ℕ → Bool) :
    ∀ G : List ℕ, G.countP p = (Finset.univ.filter fun t : Fin G.length => p G[t] = true).card
  | [] => by simp
  | a :: G => by
    rw [List.countP_cons, countP_eq_card p G, Finset.card_filter, Finset.card_filter]
    have := Fin.sum_univ_succ (n := G.length) (fun i => if p (a :: G)[i.1] = true then 1 else 0)
    erw [this]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [add_comm]; rfl

/-- Key properties of the query-driven procedure on a pattern with `c d` wildcards among
`0, …, 2cd - 1`: its output lists every position once, in `d` blocks of `2c` positions, each block
containing exactly `c` wildcards. -/
theorem key (c d : ℕ) (hc : 1 ≤ c) (w : ℕ → Bool)
    (hw : (List.range (2 * c * d)).countP w = c * d) :
    (runQ (2 * c) w (2 * c * d)).out.length = 2 * c * d ∧
    (runQ (2 * c) w (2 * c * d)).out.Nodup ∧
    (∀ x ∈ (runQ (2 * c) w (2 * c * d)).out, x < 2 * c * d) ∧
    (∀ j < d, (((runQ (2 * c) w (2 * c * d)).out.drop (2 * c * j)).take (2 * c)).countP w = c) ∧
    (runQ (2 * c) w (2 * c * d)).nb = d := by
  obtain ⟨hP, hL, hC, hB, hW⟩ := inv_runQ (2 * c) (by omega) w (2 * c * d)
  obtain ⟨hs, hnb⟩ := runQ_final w c d hc hw
  rw [hs, List.nil_append] at hP
  have hk2 : 2 * c / 2 = c := by omega
  refine ⟨by simpa using hP.length_eq, hP.nodup_iff.mpr List.nodup_range,
    fun x hx => by simpa using hP.mem_iff.mp hx, fun j hj => ?_, hnb⟩
  have := hB j (by omega); rwa [hk2] at this

/-- The output of the procedure driven by a removal set `S` (the left side's view). -/
def outOf (k N : ℕ) (S : Finset (Fin N)) : List ℕ :=
  (runWith k (fun i => if hi : i < N then decide ((⟨i, hi⟩ : Fin N) ∈ S) else false) N).out

/-- The coordinate permutation named by the removal set `S`: position `p` of the permuted string
is position `(outOf S)[p]` of the original (identity where `S` is not a valid removal set). -/
def sigma (k N : ℕ) (S : Finset (Fin N)) (p : Fin N) : Fin N :=
  if h : p.1 < (outOf k N S).length then
    if h2 : (outOf k N S)[p.1] < N then ⟨_, h2⟩ else p
  else p

/-- The removal set chosen by a query with wildcard pattern `w`. -/
def remSet (k N : ℕ) (w : ℕ → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun p => removals k w p.1 = true

theorem outOf_remSet (k N : ℕ) (w : ℕ → Bool) :
    outOf k N (remSet k N w) = (runQ k w N).out := by
  unfold outOf
  rw [runQ_eq_runWith]
  congr 1
  apply runWith_congr
  intro j hj
  simp [remSet, hj]

theorem card_remSet (k N : ℕ) (w : ℕ → Bool) : (remSet k N w).card = (runQ k w N).nb := by
  rw [runQ_nb, remSet, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if removals k w i = true then 1 else 0) N

/-- Padding of a binary string by zeros. -/
def padX {n : ℕ} (x : BinStr n) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

/-- Padding of a query by `h` zeros followed by wildcards. -/
def padY {n : ℕ} (y : QueryStr n) (h i : ℕ) : Option Bool :=
  if hi : i < n then y ⟨i, hi⟩ else if i < n + h then some false else none

/-- Wildcard pattern of the padded query. -/
def wild {n : ℕ} (y : QueryStr n) (h i : ℕ) : Bool := (padY y h i).isNone

theorem floor_half (m : ℕ) : ⌊(1 / 2 : ℝ) * m⌋₊ = m / 2 := by
  rw [show (1 / 2 : ℝ) * m = ((m : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_div_eq_div m 2

theorem wild_count (a c d h : ℕ) (hN : 2 * c * d = 2 * a + 2 * h) (y : QueryStr (2 * a))
    (hy : (specified y).card = a) :
    (List.range (2 * c * d)).countP (wild y h) = c * d := by
  rw [countP_range_eq_sum, hN, show 2 * a + 2 * h = 2 * a + h + h by ring,
    Finset.sum_range_add, Finset.sum_range_add]
  have e2 : ∑ x ∈ Finset.range h, (if wild y h (2 * a + x) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x hx; simp at hx; simp [wild, padY, hx]
  have e3 : ∑ x ∈ Finset.range h, (if wild y h (2 * a + h + x) then 1 else 0) = h := by
    rw [Finset.sum_eq_card_nsmul (b := 1)]; · simp
    intro x hx
    have h1 : ¬ (2 * a + h + x < 2 * a) := by omega
    have h2 : ¬ (2 * a + h + x < 2 * a + h) := by omega
    simp [wild, padY, h1, h2]
  have e1 : ∑ x ∈ Finset.range (2 * a), (if wild y h x then 1 else 0) = a := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => if wild y h x then 1 else 0)]
    have : ∀ i : Fin (2 * a), wild y h i = (y i).isNone := by
      intro i; simp [wild, padY, i.2]
    simp only [this]
    rw [← Finset.card_filter]
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * a)))) (fun i => y i ≠ none)
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    have : (Finset.univ.filter fun i => (y i).isNone = true) =
        Finset.univ.filter fun i => ¬ y i ≠ none := by
      ext i; simp [Option.isNone_iff_eq_none]
    rw [this]; unfold specified at hy; omega
  rw [e1, e2, e3]
  have : c * d = a + h := by nlinarith
  omega

/-- Block indexing `(j, t) ↦ 2cj + t`. -/
def idx (c d : ℕ) (j : Fin d) (t : Fin (2 * c)) : Fin (2 * c * d) :=
  ⟨t + 2 * c * j, by
    have := j.2; have := t.2
    calc t.1 + 2 * c * j.1 < 2 * c + 2 * c * j.1 := by omega
      _ = 2 * c * (j.1 + 1) := by ring
      _ ≤ 2 * c * d := Nat.mul_le_mul_left _ (by omega)⟩

theorem prod_idx {c d : ℕ} (f : Fin (2 * c * d) → ℤ) :
    ∏ j : Fin d, ∏ t : Fin (2 * c), f (idx c d j t) = ∏ p, f p := by
  let e : Fin d × Fin (2 * c) ≃ Fin (2 * c * d) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm d (2 * c)))
  have he : ∀ j t, idx c d j t = e (j, t) := by
    intro j t; ext; simp [e, idx, finProdFinEquiv]
  rw [← e.prod_comp, Fintype.prod_prod_type]
  simp only [he]

end SubsetSumPartialMatch.SubsetSum.BalanceStack

namespace SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem countP_eq_sum_getD (p : ℕ → Bool) :
    ∀ G : List ℕ, G.countP p = ∑ t ∈ Finset.range G.length, if p (G.getD t 0) then 1 else 0
  | [] => by simp
  | a :: G => by
    rw [List.countP_cons, countP_eq_sum_getD p G, List.length_cons, Finset.sum_range_succ']
    simp

/-- The permuted padded binary string, cut into `d` blocks of length `2c`. -/
def blkX (c d : ℕ) {n : ℕ} (x : BinStr n) (S : Finset (Fin (2 * c * d))) :
    Fin d → BinStr (2 * c) :=
  fun j t => padX x (sigma (2 * c) (2 * c * d) S (idx c d j t)).1

/-- The padded query permuted by its own balancing permutation, cut into `d` blocks. -/
def qY (c d h : ℕ) {n : ℕ} (y : QueryStr n) : Fin d → QueryStr (2 * c) :=
  fun j t => padY y h
    (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) (wild y h)) (idx c d j t)).1

theorem sigma_rem (c d : ℕ) (w : ℕ → Bool) (hlen : (runQ (2 * c) w (2 * c * d)).out.length = 2 * c * d)
    (hlt : ∀ x ∈ (runQ (2 * c) w (2 * c * d)).out, x < 2 * c * d) (p : Fin (2 * c * d)) :
    (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) w) p).1 =
      (runQ (2 * c) w (2 * c * d)).out.getD p.1 0 := by
  have hp : p.1 < (runQ (2 * c) w (2 * c * d)).out.length := by rw [hlen]; exact p.2
  have hl := hlt _ (List.getElem_mem hp)
  unfold sigma
  simp only [outOf_remSet]
  rw [dif_pos hp, dif_pos hl]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

end SubsetSumPartialMatch.SubsetSum.BalanceStack



namespace SubsetSumPartialMatch.SubsetSum.C32

open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack (blkX qY remSet wild padX padY sigma idx
  runQ key sigma_rem card_remSet countP_eq_sum_getD floor_half wild_count prod_idx)

/-- The tensor power `C0^{⊗d}` of a circuit. -/
def tens {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2))) (d : ℕ) :
    LinCircuit (Fin d → BinStr k) (Fin d → PMCol k (1 / 2)) where
  Mid := Fin d → C0.Mid
  midFintype := inferInstance
  L := fun xs es => ∏ b, C0.L (xs b) (es b)
  R := fun es ys => ∏ b, C0.R (es b) (ys b)

theorem tens_computes {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2)))
    (h : C0.Computes (pm k (1 / 2))) (d : ℕ) :
    (tens C0 d).Computes (tensorPow (pm k (1 / 2)) d) := by
  ext xs ys
  simp only [LinCircuit.Computes] at h
  simp only [Matrix.mul_apply, tens, tensorPow, ← h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro es _
  rw [Finset.prod_mul_distrib]

/-- Every block of the balanced query has `c` specified positions. -/
def blkOK (c d h : ℕ) {n : ℕ} (y : QueryStr n) : Prop :=
  ∀ j : Fin d, (specified (qY c d h y j)).card = ⌊(1 / 2 : ℝ) * ((2 * c : ℕ) : ℝ)⌋₊

open Classical in
/-- The circuit of Lemma 3.1 built from a circuit `E` for `P_{2c,1/2}^{⊗d}`. -/
noncomputable def balC (c d h n : ℕ)
    (E : LinCircuit (Fin d → BinStr (2 * c)) (Fin d → PMCol (2 * c) (1 / 2))) :
    LinCircuit (BinStr n) (PMCol n (1 / 2)) where
  Mid := E.Mid × (Finset.powersetCard d (Finset.univ : Finset (Fin (2 * c * d))))
  midFintype := inferInstance
  L := fun x m => E.L (blkX c d x m.2.1) m.1
  R := fun m y => if hy : m.2.1 = remSet (2 * c) (2 * c * d) (wild y.1 h) ∧ blkOK c d h y.1
    then E.R m.1 (fun j => ⟨qY c d h y.1 j, hy.2 j⟩) else 0

theorem balC_computes (c d h a : ℕ) (hc : 1 ≤ c) (hh : 2 * c * d = 2 * a + 2 * h)
    (E : LinCircuit (Fin d → BinStr (2 * c)) (Fin d → PMCol (2 * c) (1 / 2)))
    (hE : E.Computes (tensorPow (pm (2 * c) (1 / 2)) d)) :
    (balC c d h (2 * a) E).Computes (pm (2 * a) (1 / 2)) := by
  have hwc : ∀ y : PMCol (2 * a) (1 / 2),
      (List.range (2 * c * d)).countP (wild y.1 h) = c * d := fun y =>
    wild_count a c d h hh y.1 (by rw [y.2, floor_half]; omega)
  have hkey := fun y : PMCol (2 * a) (1 / 2) => key c d hc (wild y.1 h) (hwc y)
  set T : Finset (Finset (Fin (2 * c * d))) := Finset.powersetCard d Finset.univ with hT
  have hS0 : ∀ y : PMCol (2 * a) (1 / 2), remSet (2 * c) (2 * c * d) (wild y.1 h) ∈ T := by
    intro y
    rw [hT, Finset.mem_powersetCard, card_remSet]
    exact ⟨Finset.subset_univ _, (hkey y).2.2.2.2⟩
  have hsig := fun y : PMCol (2 * a) (1 / 2) =>
    sigma_rem c d (wild y.1 h) (hkey y).1 (hkey y).2.2.1
  have hblk : ∀ (y : PMCol (2 * a) (1 / 2)), blkOK c d h y.1 := by
    intro y j
    rw [floor_half (2 * c)]
    set F := (runQ (2 * c) (wild y.1 h) (2 * c * d)).out with hF
    set G := (F.drop (2 * c * j)).take (2 * c) with hG
    have hjd : 2 * c * j.1 + 2 * c ≤ 2 * c * d := by
      have := Nat.mul_le_mul_left (2 * c) (Nat.succ_le_of_lt j.2); linarith [Nat.mul_succ (2 * c) j.1]
    have hFl : F.length = 2 * c * d := (hkey y).1
    have hGl : G.length = 2 * c := by
      rw [hG, List.length_take, List.length_drop, hFl]
      exact min_eq_left (Nat.le_sub_of_add_le' hjd)
    have hGc : G.countP (wild y.1 h) = c := (hkey y).2.2.2.1 j j.2
    rw [countP_eq_sum_getD, hGl] at hGc
    have hGd : ∀ t < 2 * c, G.getD t 0 = F.getD (t + 2 * c * j) 0 := by
      intro t ht
      simp only [hG, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos ht,
        List.getElem?_drop]
      rw [add_comm]
    have hnone : (Finset.univ.filter fun t : Fin (2 * c) => ¬ qY c d h y.1 j t ≠ none).card = c := by
      rw [Finset.card_filter]
      refine Eq.trans ?_ hGc
      rw [← Fin.sum_univ_eq_sum_range (fun t => if wild y.1 h (G.getD t 0) then 1 else 0)]
      apply Finset.sum_congr rfl
      intro t _
      simp only [qY, hsig y, idx, ← hF, hGd t t.2, wild, not_not, Option.isNone_iff_eq_none]
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * c)))) (fun t => qY c d h y.1 j t ≠ none)
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    unfold specified
    omega
  let bY : PMCol (2 * a) (1 / 2) → Fin d → PMCol (2 * c) (1 / 2) :=
    fun y j => ⟨qY c d h y.1 j, hblk y j⟩
  have hR : ∀ m y, (balC c d h (2 * a) E).R m y =
      if m.2.1 = remSet (2 * c) (2 * c * d) (wild y.1 h) then E.R m.1 (bY y) else 0 := by
    intro m y
    simp only [balC]
    by_cases h1 : m.2.1 = remSet (2 * c) (2 * c * d) (wild y.1 h)
    · rw [dif_pos ⟨h1, hblk y⟩, if_pos h1]
    · rw [dif_neg (fun h' => h1 h'.1), if_neg h1]
  have hbij : ∀ y : PMCol (2 * a) (1 / 2),
      Function.Bijective (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) (wild y.1 h))) := by
    intro y
    rw [← Finite.injective_iff_bijective]
    intro p q hpq
    have e := congrArg Fin.val hpq
    rw [hsig y, hsig y] at e
    have hl := (hkey y).1
    have hp : p.1 < (runQ (2 * c) (wild y.1 h) (2 * c * d)).out.length := by rw [hl]; exact p.2
    have hq : q.1 < (runQ (2 * c) (wild y.1 h) (2 * c * d)).out.length := by rw [hl]; exact q.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
      List.getElem?_eq_getElem hq, Option.getD_some] at e
    exact Fin.ext (((hkey y).2.1.getElem_inj_iff).mp e)
  ext x y
  rw [Matrix.mul_apply]
  simp only [hR]
  change ∑ m : E.Mid × T, E.L (blkX c d x m.2.1) m.1 *
      (if m.2.1 = remSet (2 * c) (2 * c * d) (wild y.1 h) then E.R m.1 (bY y) else 0) = _
  rw [Fintype.sum_prod_type]
  have inner : ∀ e : E.Mid, ∑ S : T, E.L (blkX c d x S.1) e *
      (if S.1 = remSet (2 * c) (2 * c * d) (wild y.1 h) then E.R e (bY y) else 0) =
      E.L (blkX c d x (remSet (2 * c) (2 * c * d) (wild y.1 h))) e * E.R e (bY y) := by
    intro e
    rw [Finset.sum_eq_single ⟨_, hS0 y⟩]
    · simp
    · intro S _ hS
      rw [if_neg, mul_zero]
      intro h'; exact hS (Subtype.ext h')
    · simp
  simp only [inner]
  have hEx := congrFun (congrFun hE (blkX c d x (remSet (2 * c) (2 * c * d) (wild y.1 h)))) (bY y)
  rw [Matrix.mul_apply] at hEx
  rw [hEx]
  simp only [tensorPow, pm, pmEntry, bY, qY, blkX]
  rw [prod_idx (fun p => P1 (padX x (sigma (2 * c) (2 * c * d)
    (remSet (2 * c) (2 * c * d) (wild y.1 h)) p).1)
    (padY y.1 h (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) (wild y.1 h)) p).1))]
  have hpc := (Equiv.ofBijective _ (hbij y)).prod_comp
    (fun p : Fin (2 * c * d) => P1 (padX x p.1) (padY y.1 h p.1))
  simp only [Equiv.ofBijective_apply] at hpc
  rw [hpc]
  rw [Fin.prod_univ_eq_prod_range (fun i => P1 (padX x i) (padY y.1 h i)), hh,
    Finset.prod_range_add]
  have hone : ∏ i ∈ Finset.range (2 * h), P1 (padX x (2 * a + i)) (padY y.1 h (2 * a + i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have h1 : ¬ (2 * a + i < 2 * a) := by omega
    simp only [padX, padY, dif_neg h1]
    split_ifs <;> simp [P1]
  rw [hone, mul_one, ← Fin.prod_univ_eq_prod_range (fun i => P1 (padX x i) (padY y.1 h i))]
  apply Finset.prod_congr rfl
  intro i _
  simp [padX, padY, i.2]

/-! ## The family `C_n` -/

/-- Number of blocks `d = ⌈n / 2c⌉`. -/
def dd (c n : ℕ) : ℕ := (n + 2 * c - 1) / (2 * c)

/-- Padding length `h = (2cd - n)/2`. -/
def hh (c n : ℕ) : ℕ := (2 * c * dd c n - n) / 2

theorem dd_spec (c a : ℕ) (hc : 1 ≤ c) : 2 * a ≤ 2 * c * dd c (2 * a) ∧
    2 * c * dd c (2 * a) = 2 * a + 2 * hh c (2 * a) ∧ 2 * c * dd c (2 * a) < 2 * a + 2 * c := by
  unfold hh dd
  have h1 := Nat.div_add_mod (2 * a + 2 * c - 1) (2 * c)
  have h2 := Nat.mod_lt (2 * a + 2 * c - 1) (show 0 < 2 * c by omega)
  have e : 2 * c * ((2 * a + 2 * c - 1) / (2 * c)) = 2 * (c * ((2 * a + 2 * c - 1) / (2 * c))) := by
    ring
  refine ⟨by omega, ?_, by omega⟩
  rw [e]; omega

/-- The circuits `C_n` of Corollary 3.2. -/
noncomputable def Cn (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2))) (n : ℕ) :
    LinCircuit (BinStr n) (PMCol n (1 / 2)) :=
  balC c (dd c n) (hh c n) n (tens C0 (dd c n))

theorem Cn_computes (c : ℕ) (hc : 1 ≤ c) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2)))
    (h0 : C0.Computes (pm (2 * c) (1 / 2))) (n : ℕ) (hn : Even n) :
    (Cn c C0 n).Computes (pm n (1 / 2)) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by obtain ⟨r, hr⟩ := hn; omega⟩
  exact balC_computes c _ _ a hc (dd_spec c a hc).2.1 _ (tens_computes C0 h0 _)

/-! ## Names -/

/-- Encoding of the middle gates of `C0`. -/
noncomputable def enc {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2))) (e : C0.Mid) : ℕ :=
  (Fintype.equivFin C0.Mid e).val

/-- The base `B = |Mid(C0)| + 1`. -/
def base {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2))) : ℕ := Fintype.card C0.Mid + 1

theorem enc_lt {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2))) (e : C0.Mid) :
    enc C0 e < base C0 := by
  unfold enc base; have := (Fintype.equivFin C0.Mid e).2; omega

theorem enc_inj {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2))) {e e' : C0.Mid}
    (h : enc C0 e = enc C0 e') : e = e' :=
  (Fintype.equivFin C0.Mid).injective (Fin.ext h)

/-- The base-`B` number of a tuple of middle gates. -/
noncomputable def tupNum {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2))) {d : ℕ}
    (f : Fin d → C0.Mid) : ℕ :=
  ∑ i : Fin d, enc C0 (f i) * base C0 ^ (i : ℕ)

theorem tupNum_spec {k : ℕ} (C0 : LinCircuit (BinStr k) (PMCol k (1 / 2))) {d : ℕ} :
    (∀ f : Fin d → C0.Mid, tupNum C0 f < base C0 ^ d) ∧
      Function.Injective (tupNum C0 (d := d)) := by
  let g : (Fin d → C0.Mid) → (Fin d → Fin (base C0)) := fun f i => ⟨enc C0 (f i), enc_lt C0 (f i)⟩
  have hg : ∀ f, tupNum C0 f = (finFunctionFinEquiv (g f) : ℕ) := by
    intro f; rw [finFunctionFinEquiv_apply]; rfl
  refine ⟨fun f => by rw [hg]; exact (finFunctionFinEquiv (g f)).2, fun f f' hf => ?_⟩
  rw [hg, hg] at hf
  have := finFunctionFinEquiv.injective (Fin.ext hf)
  funext i
  have h2 := congrArg Fin.val (congrFun this i)
  exact enc_inj C0 h2

/-- Integer names of the middle gates of `C_n`. -/
noncomputable def nameN (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2))) (n : ℕ)
    (m : (Cn c C0 n).Mid) : ℤ :=
  (tupNum C0 (d := dd c n) m.1 : ℤ) + (base C0 : ℤ) ^ dd c n * (xOf m.2.1 : ℤ)

theorem nameN_inj (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2))) (n : ℕ) :
    Function.Injective (nameN c C0 n) := by
  intro m m' h
  obtain ⟨hlt, hinj⟩ := tupNum_spec C0 (d := dd c n)
  have h1 := hlt m.1; have h2 := hlt m'.1
  unfold nameN at h
  have hB : 0 < base C0 ^ dd c n := by unfold base; positivity
  have hN : (tupNum C0 m.1 + base C0 ^ dd c n * xOf m.2.1 : ℕ) =
      tupNum C0 m'.1 + base C0 ^ dd c n * xOf m'.2.1 := by exact_mod_cast h
  have e1 := congrArg (· % base C0 ^ dd c n) hN
  have e2 := congrArg (· / base C0 ^ dd c n) hN
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e1
  rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h1,
    Nat.div_eq_of_lt h2] at e2
  have hf := hinj e1
  have hS := xOf_inj (by simpa using e2)
  exact Prod.ext hf (Subtype.ext hS)

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part E: single-step primitives and the stack procedure on the RAM
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

/-- One instruction as a block. -/
abbrev I (i : Instr) : Block := Block.straight [i]

infixr:60 " ;; " => Block.seq

theorem ad_ne_reg {j i a : ℕ} (h : a < 64) : ad j i ≠ a := by unfold ad; omega
theorem reg_ne_ad {j i a : ℕ} (h : a < 64) : a ≠ ad j i := by unfold ad; omega
theorem ad_ne_ad {j j' i i' : ℕ} (hj : j < 16) (hj' : j' < 16) (h : j ≠ j' ∨ i ≠ i') :
    ad j i ≠ ad j' i' := by unfold ad; omega

/-- Only the cell `x` changed. -/
def Only1 (x : ℕ) (m m' : Mem) : Prop := ∀ a, a ≠ x → m' a = m a

/-- Only the cell `x` and the scratch registers changed. -/
def Only3 (x : ℕ) (m m' : Mem) : Prop := ∀ a, a ≠ x → a ≠ 62 → a ≠ 63 → m' a = m a

theorem rq_op {W : ℕ} (i : Instr) {m : Mem} (h : IOK W i m) :
    RQ W (I i) m (fun m' => m' = mexec i m) 1 :=
  RQ.str (by simp [h]) (by simp) (by simp)

theorem rq_const {W d : ℕ} {v : ℤ} {m : Mem} (hd : d < 64) (hv : wordLen v ≤ W) :
    RQ W (I (.const d v)) m (fun m' => m' d = v ∧ Only1 d m m') 1 :=
  (rq_op (.const d v) (show IOK W (.const d v) m from ⟨hd, hv⟩)).mono (fun m' h => by
    subst h; exact ⟨by simp [mexec], fun a ha => by simp [mexec, Function.update_of_ne ha]⟩) le_rfl

theorem rq_add {W d a b : ℕ} {m : Mem} (hd : d < 64) (ha : a < 64) (hb : b < 64)
    (hv : wordLen (m a + m b) ≤ W) :
    RQ W (I (.add d a b)) m (fun m' => m' d = m a + m b ∧ Only1 d m m') 1 :=
  (rq_op (.add d a b) (show IOK W (.add d a b) m from ⟨hd, ha, hb, hv⟩)).mono (fun m' h => by
    subst h; exact ⟨by simp [mexec], fun x hx => by simp [mexec, Function.update_of_ne hx]⟩) le_rfl

theorem rq_sub {W d a b : ℕ} {m : Mem} (hd : d < 64) (ha : a < 64) (hb : b < 64)
    (hv : wordLen (m a - m b) ≤ W) :
    RQ W (I (.sub d a b)) m (fun m' => m' d = m a - m b ∧ Only1 d m m') 1 :=
  (rq_op (.sub d a b) (show IOK W (.sub d a b) m from ⟨hd, ha, hb, hv⟩)).mono (fun m' h => by
    subst h; exact ⟨by simp [mexec], fun x hx => by simp [mexec, Function.update_of_ne hx]⟩) le_rfl

theorem rq_mul {W d a b : ℕ} {m : Mem} (hd : d < 64) (ha : a < 64) (hb : b < 64)
    (hv : wordLen (m a * m b) ≤ W) :
    RQ W (I (.mul d a b)) m (fun m' => m' d = m a * m b ∧ Only1 d m m') 1 :=
  (rq_op (.mul d a b) (show IOK W (.mul d a b) m from ⟨hd, ha, hb, hv⟩)).mono (fun m' h => by
    subst h; exact ⟨by simp [mexec], fun x hx => by simp [mexec, Function.update_of_ne hx]⟩) le_rfl

theorem rq_div {W d a b : ℕ} {m : Mem} (hd : d < 64) (ha : a < 64) (hb : b < 64) :
    RQ W (I (.div d a b)) m (fun m' => m' d = m a / m b ∧ Only1 d m m') 1 :=
  (rq_op (.div d a b) (show IOK W (.div d a b) m from ⟨hd, ha, hb⟩)).mono (fun m' h => by
    subst h; exact ⟨by simp [mexec], fun x hx => by simp [mexec, Function.update_of_ne hx]⟩) le_rfl

theorem rq_mod {W d a b : ℕ} {m : Mem} (hd : d < 64) (ha : a < 64) (hb : b < 64) :
    RQ W (I (.mod d a b)) m (fun m' => m' d = m a % m b ∧ Only1 d m m') 1 :=
  (rq_op (.mod d a b) (show IOK W (.mod d a b) m from ⟨hd, ha, hb⟩)).mono (fun m' h => by
    subst h; exact ⟨by simp [mexec], fun x hx => by simp [mexec, Function.update_of_ne hx]⟩) le_rfl

theorem rq_rd {W v j i n : ℕ} {m : Mem} (hv : v < 62) (hi : i < 62) (hj : j < 16) (hW : 8 ≤ W)
    (hn : m i = n) (hb : wordLen ((ad j n : ℕ) : ℤ) ≤ W) :
    RQ W (Block.straight (rd v j i)) m (fun m' => m' v = m (ad j n) ∧ Only3 v m m') 5 := by
  have h0 : 0 ≤ m i := by rw [hn]; positivity
  have ht : (m i).toNat = n := by rw [hn]; simp
  refine RQ.str (OKs_rd hv hi hj m hW h0 (by rw [ht]; exact hb)) ?_ (by simp [rd])
  rw [rd_eq hv hi m h0, ht]
  refine ⟨by simp, fun a h1 h2 h3 => ?_⟩
  rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]

theorem rq_wr {W v j i n : ℕ} {m : Mem} (hv : v < 62) (hi : i < 62) (hj : j < 16) (hW : 8 ≤ W)
    (hn : m i = n) (hb : wordLen ((ad j n : ℕ) : ℤ) ≤ W) :
    RQ W (Block.straight (wr j i v)) m (fun m' => m' (ad j n) = m v ∧ Only3 (ad j n) m m') 5 := by
  have h0 : 0 ≤ m i := by rw [hn]; positivity
  have ht : (m i).toNat = n := by rw [hn]; simp
  refine RQ.str (OKs_wr hv hi hj m hW h0 (by rw [ht]; exact hb)) ?_ (by simp [wr])
  rw [wr_eq hv hi m h0, ht]
  refine ⟨by simp, fun a h1 h2 h3 => ?_⟩
  rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]

theorem RQ.seq' {W : ℕ} {B₁ B₂ : Block} {m₀ : Mem} {Q₁ Q₂ : Mem → Prop} {T₁ T₂ T : ℕ}
    (h₁ : RQ W B₁ m₀ Q₁ T₁) (h₂ : ∀ m, Q₁ m → RQ W B₂ m Q₂ T₂) (hT : T₁ + T₂ ≤ T) :
    RQ W (B₁ ;; B₂) m₀ Q₂ T :=
  (RQ.seq h₁ h₂).mono (fun _ h => h) hT

/-! ## Representation of the stack procedure's state

Registers: 16 position `i`, 17 stack size, 18 output size, 19 loop counter, 21 pop counter,
22 popped entry, 27 decision. Array 1 holds the stack (bottom first), array 2 the output. -/

def StkRep (m : Mem) (stk out : List ℕ) : Prop :=
  m 17 = stk.length ∧ (∀ j < stk.length, m (ad 1 j) = (stk.reverse.getD j 0 : ℤ)) ∧
  m 18 = out.length ∧ (∀ q < out.length, m (ad 2 q) = (out.getD q 0 : ℤ))

def push : Block := Block.straight (wr 1 17 16) ;; I (.add 17 17 9)

def pop1 : Block :=
  Block.ite 17 (I (.sub 17 17 9) ;; Block.straight (rd 22 1 17) ;; Block.straight (wr 2 18 22) ;;
    I (.add 18 18 9)) Block.skip

def popK (k : ℕ) : Block := I (.const 21 (k : ℤ)) ;; forLoop 21 9 pop1

def stIter (k : ℕ) (D : Block) : Block :=
  push ;; D ;; Block.ite 27 (popK k) Block.skip ;; I (.add 16 16 9)

def stRun (k : ℕ) (D : Block) : Block :=
  I (.const 16 0) ;; I (.const 17 0) ;; I (.const 18 0) ;; I (.const 19 0) ;; I (.add 19 19 1) ;;
    forLoop 19 9 (stIter k D)

/-- The registers and arrays the stack procedure may change (besides the decision block's). -/
def stRegs : List ℕ := [16, 17, 18, 19, 21, 22, 27, 62, 63]

theorem only1_fr {rs js : List ℕ} {x : ℕ} (hx : x ∈ rs) {m m' : Mem} (h : Only1 x m m') :
    Fr rs js m m' := fun a ha _ => h a (fun e => ha (e ▸ hx))

theorem only3_fr_reg {rs js : List ℕ} {x : ℕ} (hx : x ∈ rs) (h62 : 62 ∈ rs) (h63 : 63 ∈ rs)
    {m m' : Mem} (h : Only3 x m m') : Fr rs js m m' :=
  fun a ha _ => h a (fun e => ha (e ▸ hx)) (fun e => ha (e ▸ h62)) (fun e => ha (e ▸ h63))

theorem only3_fr_arr {rs js : List ℕ} {j n : ℕ} (hj : j ∈ js) (h62 : 62 ∈ rs) (h63 : 63 ∈ rs)
    {m m' : Mem} (h : Only3 (ad j n) m m') : Fr rs js m m' :=
  fun a ha hjs => h a (hjs j hj n) (fun e => ha (e ▸ h62)) (fun e => ha (e ▸ h63))

end SubsetSumPartialMatch.SubsetSum.C32

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

theorem getD_snoc (l : List ℕ) (a q : ℕ) (hq : q ≤ l.length) :
    (l ++ [a]).getD q 0 = if q < l.length then l.getD q 0 else a := by
  split_ifs with h
  · exact List.getD_append l [a] 0 q h
  · have : q = l.length := by omega
    subst this; simp

theorem fr_arr' {rs js : List ℕ} {m m' : Mem} (h : Fr rs js m m') {j : ℕ} (hj : j < 16)
    (hjs : j ∉ js) (hjs16 : ∀ j' ∈ js, j' < 16) (hrs : ∀ r ∈ rs, r < 64) (i : ℕ) :
    m' (ad j i) = m (ad j i) :=
  h.arr hj (fun j' hj' => ⟨hjs16 j' hj', fun e => hjs (e ▸ hj')⟩) i hrs

theorem fr_reg' {rs js : List ℕ} {m m' : Mem} (h : Fr rs js m m') {r : ℕ} (hr : r < 64)
    (hrs : r ∉ rs) : m' r = m r := h.reg hr hrs

theorem rq_pop1 {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (stk out : List ℕ) (hb : 16 * (stk.length + out.length) + 200 ≤ Γ) (m : Mem)
    (hS : StkRep m stk out) (h9 : m 9 = 1) :
    RQ W pop1 m (fun m' => StkRep m' stk.tail (out ++ stk.take 1) ∧
      Fr [17, 18, 22, 62, 63] [2] m m') 13 := by
  obtain ⟨h17, hst, h18, hout⟩ := hS
  rcases stk with _ | ⟨a, s⟩
  · refine RQ.ite (T := 12) (by norm_num) (fun h => by simp [h17] at h) (fun _ => RQ.skip ?_ 12)
    exact ⟨⟨h17, hst, by simpa using h18, by simpa using hout⟩, Fr.refl _ _ _⟩
  · refine RQ.ite (T := 12) (by norm_num) (fun _ => ?_) (fun h => by simp [h17] at h; omega)
    simp only [List.length_cons] at h17 hb hst
    refine RQ.mono (T := 1 + (5 + (5 + 1))) ?_ (fun _ h => h) (by norm_num)
    refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_))
      fun m1 ⟨e1, o1⟩ => ?_
    · rw [h17, h9]; omega
    have e1' : m1 17 = (s.length : ℤ) := by rw [e1, h17, h9]; push_cast; ring
    refine RQ.seq (rq_rd (n := s.length) (by norm_num) (by norm_num) (by norm_num) hW8 e1'
      (hwl _ ?_)) fun m2 ⟨e2, o2⟩ => ?_
    · unfold ad; simp; omega
    have e18 : m2 18 = (out.length : ℤ) := by
      rw [o2 18 (by norm_num) (by norm_num) (by norm_num), o1 18 (by norm_num), h18]
    have e22 : m2 22 = (a : ℤ) := by
      rw [e2, o1 _ (ad_ne_reg (by norm_num)), hst _ (by omega)]
      simp [List.reverse_cons]
    refine RQ.seq (rq_wr (n := out.length) (by norm_num) (by norm_num) (by norm_num) hW8 e18
      (hwl _ ?_)) fun m3 ⟨e3, o3⟩ => ?_
    · unfold ad; simp; omega
    have e18' : m3 18 = (out.length : ℤ) := by rw [o3 18 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), e18]
    have e9 : m3 9 = 1 := by
      rw [o3 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        o2 9 (by norm_num) (by norm_num) (by norm_num), o1 9 (by norm_num), h9]
    refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_))
      (fun m4 ⟨e4, o4⟩ => ?_) le_rfl
    · rw [e18', e9]; omega
    have hF : Fr [17, 18, 22, 62, 63] [2] m m4 :=
      ((((only1_fr (by simp) o1).trans (only3_fr_reg (by simp) (by simp) (by simp) o2)).trans
        (only3_fr_arr (by simp) (by simp) (by simp) o3)).trans (only1_fr (by simp) o4))
    refine ⟨⟨?_, fun j hj => ?_, ?_, fun q hq => ?_⟩, hF⟩
    · simp only [List.tail_cons]
      rw [o4 17 (by norm_num), o3 17 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        o2 17 (by norm_num) (by norm_num) (by norm_num), e1']
    · simp only [List.tail_cons] at hj ⊢
      rw [fr_arr' hF (by norm_num) (by simp) (by simp) (by simp), hst j (by omega)]
      simp only [List.reverse_cons]
      congr 1
      exact_mod_cast List.getD_append _ _ 0 j (by simpa using hj)
    · simp only [List.take_succ_cons, List.take_zero, List.length_append, List.length_singleton]
      rw [e4, e18', e9]; push_cast; ring
    · simp only [List.take_succ_cons, List.take_zero, List.length_append,
        List.length_singleton] at hq ⊢
      rw [o4 _ (ad_ne_reg (by norm_num)), getD_snoc _ _ _ (by omega)]
      split_ifs with hq'
      · rw [o3 _ (ad_ne_ad (by norm_num) (by norm_num) (Or.inr (by omega)))
          (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          o2 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          o1 _ (ad_ne_reg (by norm_num)), hout q hq']
      · have : q = out.length := by omega
        subst this; rw [e3, e22]

theorem StkRep.upd {m : Mem} {stk out : List ℕ} (h : StkRep m stk out) {r : ℕ} (hr : r < 64)
    (h17 : r ≠ 17) (h18 : r ≠ 18) (v : ℤ) : StkRep (Function.update m r v) stk out := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, fun j hj => ?_, ?_, fun q hq => ?_⟩
  · rw [Function.update_of_ne (Ne.symm h17)]; exact a
  · rw [Function.update_of_ne (ad_ne_reg hr)]; exact b j hj
  · rw [Function.update_of_ne (Ne.symm h18)]; exact c
  · rw [Function.update_of_ne (ad_ne_reg hr)]; exact d q hq

theorem StkRep.fr {m m' : Mem} {stk out : List ℕ} (h : StkRep m stk out) {rs js : List ℕ}
    (hF : Fr rs js m m') (hrs : ∀ r ∈ rs, r < 64 ∧ r ≠ 17 ∧ r ≠ 18) (hjs : ∀ j ∈ js, j < 16 ∧ j ≠ 1 ∧ j ≠ 2) :
    StkRep m' stk out := by
  obtain ⟨a, b, c, d⟩ := h
  have hr : ∀ r ∈ rs, r < 64 := fun r h => (hrs r h).1
  refine ⟨?_, fun j hj => ?_, ?_, fun q hq => ?_⟩
  · rw [fr_reg' hF (by norm_num) (fun h => (hrs _ h).2.1 rfl)]; exact a
  · rw [hF.arr (by norm_num) (fun j' h => ⟨(hjs j' h).1, (hjs j' h).2.1⟩) j hr]; exact b j hj
  · rw [fr_reg' hF (by norm_num) (fun h => (hrs _ h).2.2 rfl)]; exact c
  · rw [hF.arr (by norm_num) (fun j' h => ⟨(hjs j' h).1, (hjs j' h).2.2⟩) q hr]; exact d q hq

theorem rq_popK {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (k : ℕ) (hk : k ≤ Γ) (L out : List ℕ) (hb : 16 * (L.length + out.length) + 200 ≤ Γ) (m : Mem)
    (hS : StkRep m L out) (h9 : m 9 = 1) :
    RQ W (popK k) m (fun m' => StkRep m' (L.drop k) (out ++ L.take k) ∧
      Fr [17, 18, 21, 22, 62, 63] [2] m m' ∧ m' 9 = 1) (1 + (k * (13 + 3) + 1)) := by
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simpa using hk))) fun m1 ⟨e1, o1⟩ => ?_
  have hF1 : Fr [17, 18, 21, 22, 62, 63] [2] m m1 := only1_fr (by simp) o1
  refine (RQ.for (T := 13) (by norm_num) (by norm_num) (by norm_num) k (hwl _ (by simpa using hk))
    (fun j m' => StkRep m' (L.drop j) (out ++ L.take j) ∧ Fr [17, 18, 21, 22, 62, 63] [2] m m')
    ?_ ?_ ⟨by simpa using hS.fr (only1_fr (rs := [21]) (js := []) (by simp) o1) (by simp) (by simp), hF1⟩ e1
    (by rw [o1 9 (by norm_num), h9])).mono (fun m' h => ⟨h.1.1, h.1.2, h.2.2⟩) le_rfl
  · intro j m' v ⟨hS', hF'⟩
    exact ⟨hS'.upd (by norm_num) (by norm_num) (by norm_num) v,
      hF'.trans (Fr.upd_reg (by simp) v)⟩
  · intro j hj m' ⟨hS', hF'⟩ h21 h9'
    refine (rq_pop1 hW8 hwl (L.drop j) (out ++ L.take j) ?_ m' hS' h9').mono
      (fun m'' ⟨hS'', hF''⟩ => ⟨⟨?_, hF'.trans (hF''.mono (by simp) (by simp))⟩, ?_, ?_⟩) le_rfl
    · simp only [List.length_drop, List.length_append, List.length_take]
      have := Nat.min_le_right j L.length; omega
    · rwa [List.tail_drop, List.append_assoc, ← List.take_add] at hS''
    · exact fr_reg' hF'' (by norm_num) (by simp)
    · rw [fr_reg' hF'' (by norm_num) (by simp), h9']

theorem rq_push {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (stk out : List ℕ) (i : ℕ) (hb : 16 * (stk.length + 1) + 200 ≤ Γ) (m : Mem)
    (hS : StkRep m stk out) (h16 : m 16 = i) (h9 : m 9 = 1) :
    RQ W push m (fun m' => StkRep m' (i :: stk) out ∧ Fr [17, 62, 63] [1] m m') (5 + 1) := by
  obtain ⟨h17, hst, h18, hout⟩ := hS
  refine RQ.seq (rq_wr (n := stk.length) (by norm_num) (by norm_num) (by norm_num) hW8 h17
    (hwl _ ?_)) fun m1 ⟨e1, o1⟩ => ?_
  · unfold ad; simp; omega
  have e17 : m1 17 = (stk.length : ℤ) := by
    rw [o1 17 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), h17]
  have e9 : m1 9 = 1 := by rw [o1 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), h9]
  refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_))
    (fun m2 ⟨e2, o2⟩ => ?_) le_rfl
  · rw [e17, e9]; omega
  have hF : Fr [17, 62, 63] [1] m m2 :=
    (only3_fr_arr (by simp) (by simp) (by simp) o1).trans (only1_fr (by simp) o2)
  refine ⟨⟨?_, fun j hj => ?_, ?_, fun q hq => ?_⟩, hF⟩
  · rw [e2, e17, e9]; simp
  · simp only [List.length_cons] at hj
    rw [o2 _ (ad_ne_reg (by norm_num)), List.reverse_cons, getD_snoc _ _ _ (by simp; omega)]
    split_ifs with hj'
    · rw [o1 _ (ad_ne_ad (by norm_num) (by norm_num) (Or.inr (by simp at hj'; omega)))
        (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), hst j (by simpa using hj')]
    · have : j = stk.length := by simp at hj'; omega
      subst this; rw [e1, h16]
  · rw [fr_reg' hF (by norm_num) (by simp), h18]
  · rw [fr_arr' hF (by norm_num) (by simp) (by simp) (by simp), hout q hq]

open SubsetSumPartialMatch.SubsetSum.BalanceStack (runWith pushStep) in
theorem runWith_len (k : ℕ) (R : ℕ → Bool) : ∀ i,
    (runWith k R i).stack.length + (runWith k R i).out.length = i ∧
      ∀ x ∈ (runWith k R i).stack ++ (runWith k R i).out, x < i
  | 0 => by simp [runWith, SubsetSumPartialMatch.SubsetSum.BalanceStack.init]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := runWith_len k R i
    simp only [runWith, pushStep]
    split_ifs
    · refine ⟨?_, fun x hx => ?_⟩
      · simp only [List.length_drop, List.length_append, List.length_take, List.length_cons]
        have := Nat.min_le_right k ((runWith k R i).stack.length + 1); omega
      · simp only [List.mem_append] at hx
        rcases hx with hx | hx | hx
        · have := List.mem_of_mem_drop hx
          simp only [List.mem_cons] at this
          rcases this with rfl | h
          · omega
          · have := h2 x (by simp [h]); omega
        · have := h2 x (by simp [hx]); omega
        · have := List.mem_of_mem_take hx
          simp only [List.mem_cons] at this
          rcases this with rfl | h
          · omega
          · have := h2 x (by simp [h]); omega
    · refine ⟨by simp; omega, fun x hx => ?_⟩
      simp only [List.cons_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := h2 x hx; omega

def stCost (k TD N : ℕ) : ℕ :=
  1 + (1 + (1 + (1 + (1 + (N * ((5 + 1) + (TD + ((1 + (k * (13 + 3) + 1) + 1) + 1)) + 3) + 1)))))

open SubsetSumPartialMatch.SubsetSum.BalanceStack (runWith pushStep) in
theorem rq_stRun {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (k : ℕ) (hk : k ≤ Γ) (N : ℕ) (hN : 16 * N + 300 ≤ Γ) (R : ℕ → Bool) (D : Block) (TD : ℕ)
    (Dr : List ℕ) (hDr : ∀ r ∈ Dr, r < 64 ∧ r ≠ 9 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 19)
    (J J' : ℕ → Mem → Prop)
    (hJs : ∀ i m m', J i m → Fr stRegs [1, 2] m m' → J i m')
    (hJ' : ∀ i m m', J' i m → Fr stRegs [1, 2] m m' → J (i + 1) m')
    (hD : ∀ i < N, ∀ m : Mem, m 16 = (i : ℤ) → m 9 = 1 →
      StkRep m (i :: (runWith k R i).stack) (runWith k R i).out → J i m →
      RQ W D m (fun m' => (0 < m' 27 ↔ R i = true) ∧ J' i m' ∧ Fr Dr [] m m') TD)
    (m₀ : Mem) (h9 : m₀ 9 = 1) (h1 : m₀ 1 = N) (hJ0 : J 0 m₀) :
    RQ W (stRun k D) m₀ (fun m => StkRep m (runWith k R N).stack (runWith k R N).out ∧ J N m ∧
      Fr (stRegs ++ Dr) [1, 2] m₀ m ∧ m 9 = 1) (stCost k TD N) := by
  have hDr' : ∀ r ∈ Dr, r < 64 := fun r h => (hDr r h).1
  let Inv : ℕ → Mem → Prop := fun (i : ℕ) (m : Mem) => m 16 = (i : ℤ) ∧
    StkRep m (runWith k R i).stack (runWith k R i).out ∧ J i m ∧
    Fr (stRegs ++ Dr) [1, 2] m₀ m ∧ m 9 = 1
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m3 ⟨e3, o3⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m4 ⟨e4, o4⟩ => ?_
  have hF4 : Fr stRegs [] m₀ m4 := (((only1_fr (by simp [stRegs]) o1).trans
    (only1_fr (by simp [stRegs]) o2)).trans (only1_fr (by simp [stRegs]) o3)).trans
    (only1_fr (by simp [stRegs]) o4)
  have e41 : m4 1 = N := by rw [fr_reg' hF4 (by norm_num) (by simp [stRegs]), h1]
  have e49 : m4 9 = 1 := by rw [fr_reg' hF4 (by norm_num) (by simp [stRegs]), h9]
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m5 ⟨e5, o5⟩ => ?_
  · rw [e4, e41]; simp; omega
  have hF5 : Fr stRegs [] m₀ m5 := hF4.trans (only1_fr (by simp [stRegs]) o5)
  have hI0 : Inv 0 m5 := by
    refine ⟨?_, ?_, hJs 0 m₀ m5 hJ0 (hF5.mono (by simp) (by simp)),
      hF5.mono (by simp) (by simp), by rw [fr_reg' hF5 (by norm_num) (by simp [stRegs]), h9]⟩
    · rw [o5 16 (by norm_num), o4 16 (by norm_num), o3 16 (by norm_num), o2 16 (by norm_num), e1]; simp
    · simp only [runWith, SubsetSumPartialMatch.SubsetSum.BalanceStack.init]
      refine ⟨?_, fun j hj => by simp at hj, ?_, fun q hq => by simp at hq⟩
      · rw [o5 17 (by norm_num), o4 17 (by norm_num), o3 17 (by norm_num), e2]; simp
      · rw [o5 18 (by norm_num), o4 18 (by norm_num), e3]; simp
  have e519 : m5 19 = N := by rw [e5, e4, e41]; simp
  have e59 : m5 9 = 1 := by rw [fr_reg' hF5 (by norm_num) (by simp [stRegs]), h9]
  refine (RQ.for (T := (5 + 1) + (TD + ((1 + (k * (13 + 3) + 1) + 1) + 1)))
    (by norm_num) (by norm_num) (by norm_num) N (hwl _ (by simp; omega)) Inv ?_ ?_ hI0 e519 e59).mono
    (fun m ⟨⟨_, hS, hJ, hF, h9'⟩, _, _⟩ => ⟨hS, hJ, hF, h9'⟩) le_rfl
  · intro i m v ⟨a, b, c, d, e⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num), a], b.upd (by norm_num) (by norm_num) (by norm_num) v,
      hJs i m _ c (Fr.upd_reg (by simp [stRegs]) v), d.trans (Fr.upd_reg (by simp [stRegs]) v),
      by rw [Function.update_of_ne (by norm_num), e]⟩
  · intro i hi m ⟨h16, hS, hJ, hF, h9m⟩ h19 _
    obtain ⟨hl, _⟩ := runWith_len k R i
    refine RQ.seq (rq_push hW8 hwl _ _ i (by omega) m hS h16 h9m) fun ma ⟨hSa, hFa⟩ => ?_
    have ea16 : ma 16 = i := by rw [fr_reg' hFa (by norm_num) (by simp), h16]
    have ea9 : ma 9 = 1 := by rw [fr_reg' hFa (by norm_num) (by simp), h9m]
    have hJa : J i ma := hJs i m ma hJ (hFa.mono (by simp [stRegs]) (by simp))
    refine RQ.seq (hD i hi ma ea16 ea9 hSa hJa) fun mb ⟨hdec, hJb, hFb⟩ => ?_
    have eb16 : mb 16 = i := by rw [fr_reg' hFb (by norm_num) (fun h => (hDr _ h).2.2.1 rfl), ea16]
    have eb9 : mb 9 = 1 := by rw [fr_reg' hFb (by norm_num) (fun h => (hDr _ h).2.1 rfl), ea9]
    have hSb := hSa.fr hFb (fun r h => ⟨(hDr r h).1, (hDr r h).2.2.2.1, (hDr r h).2.2.2.2.1⟩) (by simp)
    let Q3 : Mem → Prop := fun mc => StkRep mc (runWith k R (i + 1)).stack (runWith k R (i + 1)).out ∧
      Fr [17, 18, 21, 22, 62, 63] [2] mb mc ∧ mc 9 = 1
    refine RQ.seq (Q₁ := Q3) (RQ.ite (by norm_num) (fun hpos => ?_) (fun hneg => ?_)) fun mc ⟨hSc, hFc, hc9⟩ => ?_
    · have hR : R i = true := hdec.1 hpos
      refine (rq_popK hW8 hwl k hk (i :: (runWith k R i).stack) (runWith k R i).out
        (by simp; omega) mb hSb eb9).mono (fun mc h => ?_) le_rfl
      simp only [Q3, runWith, pushStep, hR, if_true]
      exact h
    · have hR : R i = false := by
        cases h : R i
        · rfl
        · exact absurd (hdec.2 h) (by omega)
      refine RQ.skip ?_ _
      simp only [Q3, runWith, pushStep, hR]
      exact ⟨hSb, Fr.refl _ _ _, eb9⟩
    · refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) (fun md ⟨ed, od⟩ => ?_) le_rfl
      · rw [fr_reg' hFc (by norm_num) (by simp), eb16, hc9]; omega
      have hFcd : Fr stRegs [1, 2] mb md :=
        (hFc.mono (by simp [stRegs]) (by simp)).trans (only1_fr (by simp [stRegs]) od)
      have hFall : Fr (stRegs ++ Dr) [1, 2] m md :=
        ((hFa.mono (by intro x hx; simp [stRegs] at hx ⊢; omega) (by simp)).trans (hFb.mono (by simp) (by simp))).trans
          (hFcd.mono (by simp) (by simp))
      refine ⟨⟨?_, hSc.fr (only1_fr (rs := [16]) (js := []) (by simp) od) (by simp) (by simp),
        hJ' i mb md hJb hFcd, hF.trans hFall, ?_⟩, ?_, ?_⟩
      · rw [ed, fr_reg' hFc (by norm_num) (by simp), eb16, hc9]; push_cast; ring
      · rw [od 9 (by norm_num), hc9]
      · rw [od 19 (by norm_num), fr_reg' hFc (by norm_num) (by simp),
          fr_reg' hFb (by norm_num) (fun h => (hDr _ h).2.2.2.2.2 rfl), fr_reg' hFa (by norm_num) (by simp)]
      · rw [od 9 (by norm_num), hc9]

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part F: filling the permutation, block codes
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

/-- `POS[q] := q` for `op ≤ q < N`. -/
def fill : Block :=
  I (.sub 23 1 18) ;; forLoop 23 9 (Block.straight (wr 2 18 18) ;; I (.add 18 18 9))

theorem rq_fill {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (N L : ℕ) (hL : L ≤ N) (hN : 16 * N + 300 ≤ Γ) (out : List ℕ) (m : Mem)
    (h1 : m 1 = N) (h18 : m 18 = L) (h9 : m 9 = 1) (hout : ∀ q < L, m (ad 2 q) = out.getD q 0) :
    RQ W fill m (fun m' => (∀ q < N, m' (ad 2 q) = ((if q < L then out.getD q 0 else q : ℕ) : ℤ)) ∧
      Fr [18, 23, 62, 63] [2] m m') (1 + ((N - L) * ((5 + 1) + 3) + 1)) := by
  refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m1 ⟨e1, o1⟩ => ?_
  · rw [h1, h18]; omega
  have hF1 : Fr [18, 23, 62, 63] [2] m m1 := only1_fr (by simp) o1
  let Inv : ℕ → Mem → Prop := fun j m' => m' 18 = ((L + j : ℕ) : ℤ) ∧
    (∀ q < L + j, m' (ad 2 q) = ((if q < L then out.getD q 0 else q : ℕ) : ℤ)) ∧
    Fr [18, 23, 62, 63] [2] m m'
  refine (RQ.for (T := 5 + 1) (by norm_num) (by norm_num) (by norm_num) (N - L)
    (hwl _ (by simp; omega)) Inv ?_ ?_ ⟨?_, ?_, hF1⟩ ?_ ?_).mono
    (fun m' ⟨⟨_, h2, h3⟩, _, _⟩ => ⟨fun q hq => h2 q (by omega), h3⟩) le_rfl
  · intro j m' v ⟨a, b, c⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num), a],
      fun q hq => by rw [Function.update_of_ne (ad_ne_reg (by norm_num)), b q hq],
      c.trans (Fr.upd_reg (by simp) v)⟩
  · intro j hj m' ⟨a, b, c⟩ _ h9'
    refine RQ.seq (rq_wr (n := L + j) (by norm_num) (by norm_num) (by norm_num) hW8 a
      (hwl _ ?_)) fun m2 ⟨e2, o2⟩ => ?_
    · unfold ad; simp; omega
    have e18 : m2 18 = ((L + j : ℕ) : ℤ) := by
      rw [o2 18 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), a]
    have e9 : m2 9 = 1 := by rw [o2 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), h9']
    refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_))
      (fun m3 ⟨e3, o3⟩ => ?_) le_rfl
    · rw [e18, e9]; omega
    have hF : Fr [18, 23, 62, 63] [2] m' m3 :=
      (only3_fr_arr (by simp) (by simp) (by simp) o2).trans (only1_fr (by simp) o3)
    refine ⟨⟨?_, fun q hq => ?_, c.trans hF⟩, ?_, ?_⟩
    · rw [e3, e18, e9]; push_cast; ring
    · rw [o3 _ (ad_ne_reg (by norm_num))]
      by_cases hq' : q < L + j
      · rw [o2 _ (ad_ne_ad (by norm_num) (by norm_num) (Or.inr (by omega)))
          (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), b q hq']
      · have : q = L + j := by omega
        subst this
        rw [e2, a, if_neg (by omega)]
    · rw [o3 23 (by norm_num), o2 23 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num)]
    · rw [fr_reg' hF (by norm_num) (by simp), h9']
  · rw [o1 18 (by norm_num), h18]; simp
  · intro q hq
    rw [o1 _ (ad_ne_reg (by norm_num)), hout q (by omega), if_pos (by omega)]
  · rw [e1, h1, h18]; omega
  · rw [o1 9 (by norm_num), h9]

/-! ## Block codes -/

theorem sum_digits_lt (β : ℕ) (a : ℕ → ℕ) (ha : ∀ t, a t < β) :
    ∀ j, ∑ t ∈ Finset.range j, a t * β ^ t < β ^ j
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := sum_digits_lt β a ha j
    have h2 := ha j
    have : a j * β ^ j ≤ (β - 1) * β ^ j := Nat.mul_le_mul_right _ (by omega)
    have e : (β - 1) * β ^ j + β ^ j = β ^ j * β := by
      rw [mul_comm (β ^ j) β]; have : 1 ≤ β := by omega
      calc (β - 1) * β ^ j + β ^ j = (β - 1 + 1) * β ^ j := by ring
        _ = β * β ^ j := by rw [Nat.sub_add_cancel this]
    omega

/-- `code := Σ_{t<k} DIG[POS[k b + t]] β^t` (register 32), block index `b` in register 30. -/
def codeB (k : ℕ) : Block :=
  I (.mul 31 11 30) ;; I (.const 32 0) ;; I (.const 29 1) ;; I (.const 33 (k : ℤ)) ;;
    forLoop 33 9 (I (.add 34 31 11) ;; I (.sub 34 34 33) ;; Block.straight (rd 35 2 34) ;;
      Block.straight (rd 36 11 35) ;; I (.mul 28 36 29) ;; I (.add 32 32 28) ;; I (.mul 29 29 13))

def codeRegs : List ℕ := [28, 29, 31, 32, 33, 34, 35, 36, 62, 63]

def codeCost (k : ℕ) : ℕ :=
  1 + (1 + (1 + (1 + (k * ((1 + (1 + (5 + (5 + (1 + (1 + 1)))))) + 3) + 1))))

theorem rq_codeB {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (k β b N : ℕ) (hβ : 1 ≤ β) (hkb : k * b + k ≤ N) (hN : 16 * N + 300 ≤ Γ) (hβk : β ^ k ≤ Γ)
    (pos dig : ℕ → ℕ) (hpos : ∀ q < N, pos q < N) (hdig : ∀ p, dig p < β) (m : Mem)
    (h11 : m 11 = k) (h30 : m 30 = b) (h13 : m 13 = β) (h9 : m 9 = 1)
    (hP : ∀ q < N, m (ad 2 q) = pos q) (hD : ∀ p < N, m (ad 11 p) = dig p) :
    RQ W (codeB k) m (fun m' => m' 32 = ((∑ t ∈ Finset.range k, dig (pos (k * b + t)) * β ^ t : ℕ) : ℤ) ∧
      Fr codeRegs [] m m') (codeCost k) := by
  have hkN : k ≤ N := by nlinarith
  have hkbN : k * b ≤ N := by omega
  refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m1 ⟨e1, o1⟩ => ?_
  · rw [h11, h30, ← Nat.cast_mul, Int.natAbs_natCast]; omega
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; omega))) fun m3 ⟨e3, o3⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; omega))) fun m4 ⟨e4, o4⟩ => ?_
  have hF4 : Fr codeRegs [] m m4 := (((only1_fr (by simp [codeRegs]) o1).trans
    (only1_fr (by simp [codeRegs]) o2)).trans (only1_fr (by simp [codeRegs]) o3)).trans
    (only1_fr (by simp [codeRegs]) o4)
  let a : ℕ → ℕ := fun t => dig (pos (k * b + t))
  let Inv : ℕ → Mem → Prop := fun j m' => m' 31 = ((k * b : ℕ) : ℤ) ∧
    m' 32 = ((∑ t ∈ Finset.range j, a t * β ^ t : ℕ) : ℤ) ∧ m' 29 = ((β ^ j : ℕ) : ℤ) ∧
    Fr codeRegs [] m m'
  have hfr : ∀ {m' : Mem} {r : ℕ}, Fr codeRegs [] m m' → r < 64 → r ∉ codeRegs → m' r = m r :=
    fun h hr hn => fr_reg' h hr hn
  refine (RQ.for (T := 1 + (1 + (5 + (5 + (1 + (1 + 1)))))) (by norm_num) (by norm_num)
    (by norm_num) k (hwl _ (by simp; omega)) Inv ?_ ?_ ⟨?_, ?_, ?_, hF4⟩ e4 ?_).mono
    (fun m' ⟨⟨_, h2, _, h4⟩, _, _⟩ => ⟨h2, h4⟩) le_rfl
  · intro j m' v ⟨h1', h2', h3', h4'⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num), h1'], by rw [Function.update_of_ne (by norm_num), h2'],
      by rw [Function.update_of_ne (by norm_num), h3'], h4'.trans (Fr.upd_reg (by simp [codeRegs]) v)⟩
  · intro j hj m' ⟨i31, i32, i29, iF⟩ i33 i9
    have j11 : m' 11 = k := by rw [hfr iF (by norm_num) (by simp [codeRegs]), h11]
    have j13 : m' 13 = β := by rw [hfr iF (by norm_num) (by simp [codeRegs]), h13]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n1 ⟨f1, p1⟩ => ?_
    · rw [i31, j11]; push_cast; omega
    refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n2 ⟨f2, p2⟩ => ?_
    · rw [f1, p1 33 (by norm_num), i31, j11, i33]; push_cast; omega
    have f2' : n2 34 = ((k * b + j : ℕ) : ℤ) := by
      rw [f2, f1, p1 33 (by norm_num), i31, j11, i33]; push_cast; omega
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 f2' (hwl _ ?_))
      fun n3 ⟨f3, p3⟩ => ?_
    · unfold ad; simp; omega
    have hq : k * b + j < N := by omega
    have f3' : n3 35 = (pos (k * b + j) : ℤ) := by
      rw [f3, p2 _ (ad_ne_reg (by norm_num)), p1 _ (ad_ne_reg (by norm_num)),
        fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [codeRegs]), hP _ hq]
    have hpq := hpos _ hq
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 f3' (hwl _ ?_))
      fun n4 ⟨f4, p4⟩ => ?_
    · unfold ad; simp; omega
    have f4' : n4 36 = (a j : ℤ) := by
      rw [f4, p3 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
        p2 _ (ad_ne_reg (by norm_num)), p1 _ (ad_ne_reg (by norm_num)),
        fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [codeRegs]), hD _ hpq]
    have g29 : n4 29 = ((β ^ j : ℕ) : ℤ) := by
      rw [p4 29 (by norm_num) (by norm_num) (by norm_num), p3 29 (by norm_num) (by norm_num) (by norm_num),
        p2 29 (by norm_num), p1 29 (by norm_num), i29]
    have hpj : β ^ (j + 1) ≤ Γ := le_trans (Nat.pow_le_pow_right hβ (by omega)) hβk
    have haj : a j * β ^ j ≤ β ^ (j + 1) := by
      rw [pow_succ, mul_comm (β ^ j) β]; exact Nat.mul_le_mul_right _ (le_of_lt (hdig _))
    have hsum := sum_digits_lt β a (fun t => hdig _) (j + 1)
    rw [Finset.sum_range_succ] at hsum
    refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n5 ⟨f5, p5⟩ => ?_
    · rw [f4', g29, ← Nat.cast_mul, Int.natAbs_natCast]; omega
    have g32 : n5 32 = ((∑ t ∈ Finset.range j, a t * β ^ t : ℕ) : ℤ) := by
      rw [p5 32 (by norm_num), p4 32 (by norm_num) (by norm_num) (by norm_num),
        p3 32 (by norm_num) (by norm_num) (by norm_num), p2 32 (by norm_num), p1 32 (by norm_num), i32]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n6 ⟨f6, p6⟩ => ?_
    · rw [g32, f5, f4', g29, ← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast]; omega
    refine RQ.mono (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_))
      (fun n7 ⟨f7, p7⟩ => ?_) le_rfl
    · rw [p6 29 (by norm_num), p5 29 (by norm_num), g29, p6 13 (by norm_num), p5 13 (by norm_num),
        p4 13 (by norm_num) (by norm_num) (by norm_num), p3 13 (by norm_num) (by norm_num) (by norm_num),
        p2 13 (by norm_num), p1 13 (by norm_num), j13]
      rw [← Nat.cast_mul, ← pow_succ]; simp; omega
    have hF : Fr codeRegs [] m' n7 :=
      ((((((only1_fr (by simp [codeRegs]) p1).trans (only1_fr (by simp [codeRegs]) p2)).trans
        (only3_fr_reg (by simp [codeRegs]) (by simp [codeRegs]) (by simp [codeRegs]) p3)).trans
        (only3_fr_reg (by simp [codeRegs]) (by simp [codeRegs]) (by simp [codeRegs]) p4)).trans
        (only1_fr (by simp [codeRegs]) p5)).trans (only1_fr (by simp [codeRegs]) p6)).trans
        (only1_fr (by simp [codeRegs]) p7)
    have g13 : n6 13 = β := by
      rw [p6 13 (by norm_num), p5 13 (by norm_num),
        p4 13 (by norm_num) (by norm_num) (by norm_num), p3 13 (by norm_num) (by norm_num) (by norm_num),
        p2 13 (by norm_num), p1 13 (by norm_num), j13]
    refine ⟨⟨?_, ?_, ?_, iF.trans hF⟩, ?_, ?_⟩
    · rw [p7 31 (by norm_num), p6 31 (by norm_num), p5 31 (by norm_num),
        p4 31 (by norm_num) (by norm_num) (by norm_num), p3 31 (by norm_num) (by norm_num) (by norm_num),
        p2 31 (by norm_num), p1 31 (by norm_num), i31]
    · rw [p7 32 (by norm_num), f6, g32, f5, f4', g29, Finset.sum_range_succ]; push_cast; ring
    · rw [f7, p6 29 (by norm_num), p5 29 (by norm_num), g29, g13, pow_succ]; push_cast; ring
    · rw [p7 33 (by norm_num), p6 33 (by norm_num), p5 33 (by norm_num),
        p4 33 (by norm_num) (by norm_num) (by norm_num), p3 33 (by norm_num) (by norm_num) (by norm_num),
        p2 33 (by norm_num), p1 33 (by norm_num)]
    · rw [fr_reg' hF (by norm_num) (by simp [codeRegs]), i9]
  · rw [o4 31 (by norm_num), o3 31 (by norm_num), o2 31 (by norm_num), e1, h11, h30]; push_cast; ring
  · rw [o4 32 (by norm_num), o3 32 (by norm_num), e2]; simp
  · rw [o4 29 (by norm_num), e3]; simp
  · rw [fr_reg' hF4 (by norm_num) (by simp [codeRegs]), h9]

end SubsetSumPartialMatch.SubsetSum.C32


