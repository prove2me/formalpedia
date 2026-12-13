-- Prove2me | Definitions.hex_13.hex_07.Def_DSubmissionAdaptiveNativeSparseMiddleRoutingRAM
-- name    : DSubmissionAdaptiveNativeSparseMiddleRoutingRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:01:45.041982+00:00
-- url     : https://prove2.me/theorems/1307a195-9dc6-5d7c-ac7d-5c7874dc2099
-- title:
--   D module Submission.AdaptiveNative.SparseMiddleRoutingRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Mathlib.Combinatorics.Colex

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Indexed routing between occupied subset grades

A mask-to-rank directory is built by one scatter of the packed source masks.
Zero denotes an absent row, and each present row is stored as its rank plus one.
A tabulation over the destination grade flips a single query bit, reads the
directory and gathers the matching payload. An array payload is a RAM handle,
so the same code routes whole rows before scalar accumulation.
-/

namespace AdaptiveDFT.SparseMiddleRoutingRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset

noncomputable section

def op {t : Ty} (f : NOp) (x y : Prog false t w) : Prog false t w :=
  .comp (.fork x y) (.atom (.int f))

def get {s t : Ty} (v : Prog false s (a t)) (i : Prog false s w) : Prog false s t :=
  .comp (.fork v i) (.atom .look)

abbrev ChartInput := p w (a w)

def scatterCount : Prog false ChartInput w := .comp (.atom .snd) (.atom .len)

def scatterRow : Prog false (p ChartInput w) (p w w) :=
  .fork (get (.comp (.atom .fst) (.atom .snd)) (.atom .snd))
    (op .add (.atom .snd) (.atom (.lit 1)))

/-- Build the rank directory. The first input is the address range of a mask. -/
def scatter : Prog false ChartInput (a w) :=
  .sow (.atom .fst) scatterCount scatterRow

def directory (n : ℕ) (masks : Tape ℕ) : Tape ℕ :=
  Tape.sow n masks.len 0 (fun i => (masks.look i 0, i + 1))

theorem scatter_ok (n : ℕ) (masks : Tape ℕ) :
    (run scatter (n, masks)).OK (directory n masks)
      (24 * (masks.len + 1) + n) (max n (masks.len + 1)) := by
  let cap := max n (masks.len + 1)
  have hr (i : ℕ) (hi : i < masks.len) :
      (run scatterRow ((n, masks), i)).OK (masks.look i 0, i+1) 18 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [scatterRow, get, op, Code.run, Atom.run, NOp.run, Bill.one, Bill.word,
        Bill.pass, Bill.pay, cap]
    omega
  have hs := Bill.native_sow_ok (fun _ => 18) n masks.len cap 0 (le_max_left _ _)
    (show masks.len ≤ cap by dsimp [cap]; omega) hr
  have hc : (run scatterCount (n, masks)).OK masks.len 3 cap := by
    refine ⟨rfl, by change 3 ≤ 3; omega, ?_, by repeat constructor⟩
    change max (max 0 masks.len) 0 ≤ cap
    dsimp [cap]
    omega
  have h := ((Bill.one_ok n cap).pass (f := fun l =>
    (run scatterCount (n, masks)).pass (fun k =>
      Bill.sow l k 0 (fun i => run scatterRow ((n, masks), i)))) (hc.pass hs)).pay
    (t := 1) (Nat.zero_le cap)
  exact h.mono (by simp; omega) le_rfl

/-- Exactly one source row occupies the queried mask address. -/
theorem directory_hit {n : ℕ} (masks : Tape ℕ) {i : ℕ} (hi : i < masks.len)
    (hn : masks.look i 0 < n)
    (unique : ∀ k < masks.len, masks.look k 0 = masks.look i 0 → k = i) :
    (directory n masks).look (masks.look i 0) 0 = i+1 := by
  exact Tape.sow_look_written hn hi rfl (fun k hki hk he => (ne_of_gt hki) (unique k hk he))

theorem directory_miss {n : ℕ} (masks : Tape ℕ) {x : ℕ}
    (miss : ∀ k < masks.len, masks.look k 0 ≠ x) : (directory n masks).look x 0 = 0 := by
  have aux (k : ℕ) (hk : k ≤ masks.len) :
      (Tape.sow n k 0 (fun i => (masks.look i 0, i+1))).look x 0 = 0 := by
    induction k with
    | zero => simp [Tape.look_tab]
    | succ k ih =>
      rw [Tape.sow_succ, Tape.look_set_ne _ _ _ _ _ (Ne.symm (miss k (by omega)))]
      exact ih (by omega)
  exact aux masks.len le_rfl

/-- A bit toggle expressed using the integer instructions of the RAM. -/
def neighbor (mask stride : ℕ) : ℕ :=
  if mask / stride % 2 = 0 then mask + stride else mask - stride

/-- Arithmetic addresses agree with the insertion/deletion edges of the two pencils. -/
theorem neighbor_mask (s : Finset ℕ) (j : ℕ) :
    neighbor (∑ i ∈ s, 2^i) (2^j) =
      if j ∈ s then ∑ i ∈ s.erase j, 2^i else ∑ i ∈ insert j s, 2^i := by
  let u : ℕ := ∑ i ∈ s, 2^i
  have memBit : j ∈ s ↔ u.testBit j = true := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq] at memBit
  have hmod := Nat.mod_lt (u / 2^j) (by decide : 0 < 2)
  change neighbor u (2^j) = _
  by_cases hj : j ∈ s
  · have hbit : u / 2^j % 2 = 1 := of_decide_eq_true (memBit.mp hj)
    have hs := Finset.add_sum_erase s (fun i => 2^i : ℕ → ℕ) hj
    unfold neighbor
    rw [hbit, if_neg (by decide), if_pos hj]
    dsimp [u]
    omega
  · have hbit : u / 2^j % 2 = 0 := by
      by_contra h
      exact hj (memBit.mpr (decide_eq_true (by omega)))
    simp [neighbor, hbit, hj, Finset.sum_insert, u, Nat.add_comm]

abbrev LaneInput (t : Ty) := p w (p (a w) (p (a w) (a t)))
abbrev LaneRow (t : Ty) := p (LaneInput t) w

def dst {t : Ty} : Prog false (LaneInput t) (a w) := .comp (.atom .snd) (.atom .fst)
def mask {t : Ty} : Prog false (LaneRow t) w := get (.comp (.atom .fst) dst) (.atom .snd)
def stride {t : Ty} : Prog false (LaneRow t) w := .comp (.atom .fst) (.atom .fst)
def bit {t : Ty} : Prog false (LaneRow t) w :=
  op .mod (op .div mask stride) (.atom (.lit 2))
def flip {t : Ty} : Prog false (LaneRow t) w :=
  .ifz bit (op .add mask stride) (op .sub mask stride)
def banks {t : Ty} : Prog false (LaneRow t) (p (a w) (a t)) :=
  .comp (.atom .fst) (.comp (.atom .snd) (.atom .snd))
def encoded {t : Ty} : Prog false (LaneRow t) w :=
  get (.comp banks (.atom .fst)) flip

/-- Append a blank at the source bank's out-of-range address by using the
RAM's specified default. Decoding the rank only executes on occupied masks. -/
def readEncoded {t : Ty} : Prog false (p (a t) w) t :=
  .ifz (.atom .snd)
    (get (.atom .fst) (.comp (.atom .fst) (.atom .len)))
    (get (.atom .fst) (op .sub (.atom .snd) (.atom (.lit 1))))

def laneRow {t : Ty} : Prog false (LaneRow t) t :=
  .comp (.fork (.comp banks (.atom .snd)) encoded) readEncoded

/-- One single-query incidence transfer. Order of inputs: query stride, packed
destination masks, source rank directory, packed source payloads. -/
def lane {t : Ty} : Prog false (LaneInput t) (a t) :=
  .tab (.comp dst (.atom .len)) laneRow

def laneValue {t : Ty} (s : ℕ) (dstMasks chart : Tape ℕ) (v : Tape t.T) (i : ℕ) : t.T :=
  let r := chart.look (neighbor (dstMasks.look i 0) s) 0
  if r = 0 then t.blank else v.look (r - 1) t.blank

theorem laneRow_ok (t : Ty) (s : ℕ) (dstMasks chart : Tape ℕ) (v : Tape t.T) (bound : ℕ)
    (hm : ∀ i < dstMasks.len, dstMasks.look i 0 ≤ bound)
    (hc : ∀ x, chart.look x 0 ≤ v.len) (i : ℕ) (hi : i < dstMasks.len) :
    (run laneRow ((s, dstMasks, chart, v),i)).OK (laneValue s dstMasks chart v i) 110
      (dstMasks.len + v.len + bound + s + 2) := by
  let cap := dstMasks.len + v.len + bound + s + 2
  let input : (LaneInput t).T := (s, dstMasks, chart, v)
  let x := dstMasks.look i 0
  let r := chart.look (neighbor x s) 0
  have hx : x ≤ bound := hm i hi
  have hd : x / s ≤ x := Nat.div_le_self _ _
  have hb : x / s % 2 < 2 := Nat.mod_lt _ (by decide)
  have henc : (run encoded (input,i)).OK r 64 cap := by
    by_cases h : x / s % 2 = 0 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [encoded, get, flip, bit, mask, op, banks, dst, stride,
        Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay, Bill.one, Bill.word,
        Ty.blank, input, ← show x = dstMasks.look i 0 from rfl,
        r, neighbor, h, ite_true, ite_false, max_le_iff, and_true, cap] <;> omega
  have hv : (run (.comp banks (.atom .snd) : Prog false (LaneRow t) (a t)) (input,i)).OK
      v 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [banks, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hpair := hv.pass (f := fun a => (run encoded (input,i)).pass (fun b => Bill.one (a,b)))
    (henc.pass (Bill.one_ok (v,r) cap))
  have hread : (run (readEncoded (t := t)) (v,r)).OK (laneValue s dstMasks chart v i) 18 cap := by
    have hrc : r ≤ v.len := hc _
    change (run readEncoded (v,r)).OK (if r = 0 then t.blank else v.look (r-1) t.blank) 18 cap
    by_cases h : r = 0 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [readEncoded, get, op, Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay,
        Bill.one, Bill.word, h, cap] <;> omega
  exact ((hpair.pass hread).pay (t := 1) (Nat.zero_le cap)).mono (by decide) le_rfl

theorem lane_ok (t : Ty) (s : ℕ) (dstMasks chart : Tape ℕ) (v : Tape t.T) (bound : ℕ)
    (hm : ∀ i < dstMasks.len, dstMasks.look i 0 ≤ bound)
    (hc : ∀ x, chart.look x 0 ≤ v.len) :
    (run (lane (t := t)) (s, dstMasks, chart, v)).OK
      (Tape.tab dstMasks.len (laneValue s dstMasks chart v))
      (128 * (dstMasks.len + 1)) (dstMasks.len + v.len + bound + s + 2) := by
  let cap := dstMasks.len + v.len + bound + s + 2
  let input : (LaneInput t).T := (s, dstMasks, chart, v)
  have hr := laneRow_ok t s dstMasks chart v bound hm hc
  have ht := Bill.tab_ok (fun _ => 110) dstMasks.len cap t.blank (by dsimp [cap]; omega) hr
  have hl : (run (.comp dst (.atom .len) : Prog false (LaneInput t) w) input).OK
      dstMasks.len 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [dst, input, cap, Code.run, Atom.run, Bill.pass, Bill.pay,
      Bill.one, Bill.word]
    omega
  exact ((hl.pass ht).pay (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

/-- Every encoded rank in a freshly scattered directory fits in the packed bank. -/
theorem directory_le (n : ℕ) (masks : Tape ℕ) (x : ℕ) :
    (directory n masks).look x 0 ≤ masks.len := by
  have aux (k : ℕ) : (Tape.sow n k 0 (fun i => (masks.look i 0, i+1))).look x 0 ≤ k := by
    induction k with
    | zero => simp [Tape.look_tab]
    | succ k ih =>
      rw [Tape.sow_succ]
      by_cases he : x = masks.look k 0
      · subst x
        by_cases hl : masks.look k 0 < n
        · rw [Tape.look_set_eq _ _ _ _ (by simpa using hl)]
        · rw [Tape.look_of_le _ _ (by simpa using (Nat.le_of_not_gt hl))]
          omega
      · rw [Tape.look_set_ne _ _ _ _ _ he]
        omega
  exact aux masks.len

/-- The directory and the gather agree pointwise with the incidence matrix of
a query, for any packed ordering of distinct source masks. -/
theorem laneValue_eq_incidence (cl : Paint) (n s : ℕ) (source destination : Tape ℕ)
    (v : Tape ℂ) (i : ℕ) (bounded : ∀ k < source.len, source.look k 0 < n)
    (unique : ∀ k < source.len, ∀ l < source.len, source.look k 0 = source.look l 0 → k = l) :
    laneValue (t := c cl) s destination (directory n source) v i =
      ∑ k ∈ range source.len, if source.look k 0 = neighbor (destination.look i 0) s
        then v.look k 0 else 0 := by
  let u := neighbor (destination.look i 0) s
  change (if (directory n source).look u 0 = 0 then 0 else
    v.look ((directory n source).look u 0 - 1) 0) = _
  by_cases hit : ∃ k < source.len, source.look k 0 = u
  · obtain ⟨k, hk, hu⟩ := hit
    have enc : (directory n source).look u 0 = k+1 := hu ▸
      directory_hit source hk (bounded k hk) (fun l hl => unique l hl k hk)
    rw [enc, if_neg (by omega), Nat.add_sub_cancel]
    rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
    · exact (if_pos hu).symm
    · intro l hl hne
      apply if_neg
      intro he
      exact (hne (unique l (mem_range.mp hl) k hk (he.trans hu.symm))).elim
  · push Not at hit
    rw [directory_miss source hit, if_pos rfl]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (hit k (mem_range.mp hk))

abbrev Query (cl : Paint) := p w (a (c cl))
abbrev StepInput (cl : Paint) := p (a (Query cl)) (p (a w) (a w))
abbrev SumInput (cl : Paint) := p (StepInput cl) w
abbrev SumState (cl : Paint) := p (SumInput cl) (p w (c cl))

def queries {cl : Paint} : Prog false (SumState cl) (a (Query cl)) :=
  .comp (.atom .fst) (.comp (.atom .fst) (.atom .fst))
def queryAt {cl : Paint} : Prog false (SumState cl) (Query cl) :=
  get queries (.comp (.atom .snd) (.atom .fst))
def tables {cl : Paint} : Prog false (SumState cl) (p (a w) (a w)) :=
  .comp (.atom .fst) (.comp (.atom .fst) (.atom .snd))
def toLane {cl : Paint} : Prog false (SumState cl) (LaneRow (c cl)) :=
  .fork (.fork (.comp queryAt (.atom .fst))
    (.fork (.comp tables (.atom .fst))
      (.fork (.comp tables (.atom .snd)) (.comp queryAt (.atom .snd)))))
    (.comp (.atom .fst) (.atom .snd))

def addLane {cl : Paint} : Prog false (SumState cl) (c cl) :=
  .comp (.fork (.comp (.atom .snd) (.atom .snd)) (.comp toLane laneRow)) (.atom (.add cl))
def count {cl : Paint} : Prog false (SumInput cl) w :=
  .comp (.atom .fst) (.comp (.atom .fst) (.atom .len))

def sumLanes {cl : Paint} : Prog false (SumInput cl) (c cl) :=
  .loop count (.atom (.cz _)) addLane

/-- Sum the sparse query lanes in scalar RAM. Each query supplies its stride and
packed values at the physical coordinate being accumulated. -/
def step {cl : Paint} : Prog false (StepInput cl) (a (c cl)) :=
  .tab (.comp (.atom .snd) (.comp (.atom .fst) (.atom .len))) sumLanes

def laneSum (cl : Paint) (qs : Tape (ℕ × Tape ℂ)) (d ch : Tape ℕ) (i k : ℕ) : ℂ :=
  ∑ j ∈ range k, let q := qs.look j (0, Tape.empty ℂ)
                 laneValue (t := c cl) q.1 d ch q.2 i

/-- Work for all gathers and scalar additions on one coordinate. It is linear
in the number of destinations times the number of query lanes. -/
theorem step_ok (cl : Paint) (qs : Tape (ℕ × Tape ℂ)) (d ch : Tape ℕ) (B : ℕ)
    (hd : ∀ i < d.len, d.look i 0 ≤ B)
    (hq : ∀ j < qs.len, let q := qs.look j (0, Tape.empty ℂ)
      q.1 ≤ B ∧ q.2.len ≤ B ∧ ∀ x, ch.look x 0 ≤ q.2.len) :
    (run (step (cl := cl)) (qs,d,ch)).OK
      (Tape.tab d.len (fun i => laneSum cl qs d ch i qs.len))
      (210 * (qs.len + 1) * (d.len + 1)) (qs.len + d.len + 3*B + 2) := by
  let cap := qs.len + d.len + 3*B + 2
  let arg : (StepInput cl).T := (qs,d,ch)
  have hrow (i : ℕ) (hi : i < d.len) :
      (run sumLanes (arg,i)).OK (laneSum cl qs d ch i qs.len) (201 * (qs.len + 1)) cap := by
    let body (j : ℕ) (v : ℂ) := run (addLane (cl := cl)) ((arg,i),j,v)
    have hb (j : ℕ) (hj : j < qs.len) :
        (body j (laneSum cl qs d ch i j)).OK (laneSum cl qs d ch i (j+1)) 200 cap := by
      let q := qs.look j (0, Tape.empty ℂ)
      let acc := laneSum cl qs d ch i j
      let state : (SumState cl).T := ((arg,i),j,acc)
      have h := hq j hj
      change q.1 ≤ B ∧ q.2.len ≤ B ∧ ∀ x, ch.look x 0 ≤ q.2.len at h
      have hp : (run (toLane (cl := cl)) state).OK ((q.1,d,ch,q.2),i) 75 cap := by
        refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num [toLane, queryAt, queries, tables, get, Code.run,
          Atom.run, Bill.pass, Bill.pay, Bill.one]
      have hl := (laneRow_ok (c cl) q.1 d ch q.2 B hd h.2.2 i hi).mono le_rfl
        (show d.len + q.2.len + B + q.1 + 2 ≤ cap by dsimp [cap]; omega)
      have hlookup := (hp.pass hl).pay (t := 1) (Nat.zero_le cap)
      have ha : (run (.comp (.atom .snd) (.atom .snd) : Prog false (SumState cl) (c cl)) state).OK
          acc 3 cap := by
        refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [Code.run, Atom.run, Bill.pay, Bill.pass, Bill.one]
      have ht := ha.pass (f := fun a =>
        (run (.comp toLane laneRow) state).pass (fun y => Bill.one (a,y)))
          (hlookup.pass (Bill.one_ok (acc, laneValue (t := c cl) q.1 d ch q.2 i) cap))
      have hf := (ht.pass (f := fun z : ℂ × ℂ => Bill.one (z.1 + z.2))
        (Bill.one_ok (acc + laneValue (t := c cl) q.1 d ch q.2 i) cap)).pay
        (t := 1) (Nat.zero_le cap)
      have hadd : (fun z : ℂ × ℂ => Bill.one (z.1 + z.2)) =
          (Code.atom (r := none) (Atom.add (allow := false) cl)).run () := by
        funext z; rcases z with ⟨a,b⟩; rfl
      rw [hadd] at hf
      have hh : (run (addLane (cl := cl)) state).OK
          (acc + laneValue (t := c cl) q.1 d ch q.2 i) 200 cap :=
        hf.mono (by decide) le_rfl
      change (run addLane state).OK _ 200 cap
      rw [laneSum, sum_range_succ]
      exact hh
    have hs := Bill.native_steps_ok (v := laneSum cl qs d ch i) (f := body)
      (fun _ => 200) qs.len cap (by dsimp [cap]; omega) hb
    have hc : (run count (arg,i)).OK qs.len 5 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [count, arg, cap, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word]
      omega
    have hz : (Bill.one (0 : ℂ)).OK (laneSum cl qs d ch i 0) 1 cap := by
      simpa [laneSum] using Bill.one_ok (0 : ℂ) cap
    have hl := (hc.pass (f := fun n => (Bill.one (0 : ℂ)).pass (fun z => Bill.steps z body n))
      (hz.pass hs)).pay (t := 1) (Nat.zero_le cap)
    exact hl.mono (by simp; omega) le_rfl
  have ht := Bill.tab_ok (fun _ => 201 * (qs.len + 1)) d.len cap (0 : ℂ) (by dsimp [cap]; omega) hrow
  have hn : (run (.comp (.atom .snd) (.comp (.atom .fst) (.atom .len)) :
      Prog false (StepInput cl) w) arg).OK d.len 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [arg, cap, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word]
    omega
  exact ((hn.pass ht).pay (t := 1) (Nat.zero_le cap)).mono (by simp; nlinarith) le_rfl

/-- With the one-time directory from `scatter`, the loop computes the full
incidence sum on the supplied query images. The double sum is the matrix
specification; its source-row loop does not occur in the program. -/
theorem step_incidence_ok (cl : Paint) (n : ℕ) (qs : Tape (ℕ × Tape ℂ))
    (source destination : Tape ℕ) (B : ℕ)
    (hd : ∀ i < destination.len, destination.look i 0 ≤ B)
    (hs : ∀ k < source.len, source.look k 0 < n)
    (unique : ∀ k < source.len, ∀ l < source.len, source.look k 0 = source.look l 0 → k = l)
    (hq : ∀ j < qs.len, let q := qs.look j (0, Tape.empty ℂ)
      q.1 ≤ B ∧ q.2.len = source.len) (hb : source.len ≤ B) :
    (run (step (cl := cl)) (qs,destination,directory n source)).OK
      (Tape.tab destination.len fun i => ∑ j ∈ range qs.len,
        let q := qs.look j (0, Tape.empty ℂ)
        ∑ k ∈ range source.len, if source.look k 0 = neighbor (destination.look i 0) q.1
          then q.2.look k 0 else 0)
      (210 * (qs.len + 1) * (destination.len + 1)) (qs.len + destination.len + 3*B + 2) := by
  have h := step_ok cl qs destination (directory n source) B hd (fun j hj => by
    obtain ⟨hsz,he⟩ := hq j hj
    exact ⟨hsz, he.trans_le hb, fun x => (directory_le n source x).trans_eq he.symm⟩)
  convert h using 1
  congr 1
  funext i
  exact Finset.sum_congr rfl fun j _ => (laneValue_eq_incidence cl n _ source destination _ i hs unique).symm

end
end AdaptiveDFT.SparseMiddleRoutingRAM


