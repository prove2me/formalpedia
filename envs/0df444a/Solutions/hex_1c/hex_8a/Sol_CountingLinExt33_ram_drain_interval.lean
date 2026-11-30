-- Prove2me | solution 1 for CountingLinExt33.ram_drain_interval
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:06:25.573418+00:00
-- url     : https://prove2.me/submissions/7d0a70fc-23c1-4b9d-88fc-79b4fa68c555

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
open MinrankTW
open scoped BigOperators

section -- RAMExecComposition


namespace CountingLinExt33.RAMFootprint

open MinrankTW

theorem run_add (prog : List Instr) (c : Config) (t u : ℕ) :
    run prog c (t + u) = run prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, run, ih]

theorem runCost_add (prog : List Instr) (c : Config) (t u : ℕ) :
    runCost prog c (t + u) = runCost prog c t + runCost prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run, runCost]
  | succ t ih => rw [Nat.succ_add, runCost, ih, runCost, run, Nat.add_assoc]

end CountingLinExt33.RAMFootprint

end

section -- RAMDrainTable


namespace CountingLinExt33.RAMDrainTable

open MinrankTW CountingLinExt33.RAMFootprint
open scoped BigOperators

/-- Registers 0 and 1 hold the base and length. Registers 2–7 are scratch,
with register 6 containing the sum at the continuation. -/
def block (entry : ℕ) : List Instr :=
  [.const 2 0, .const 3 1, .add 4 0 2, .add 5 1 2, .const 6 0,
    .jz 5 (entry + 12), .load 7 4, .add 6 6 7, .store 4 2,
    .add 4 4 3, .sub 5 5 3, .jz 2 (entry + 5)]

def program (head suffix : List Instr) : List Instr :=
  (head ++ block head.length) ++ suffix

def intervalTotal (m : ℕ → ℕ) (p len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, m (p + i)

private def cleared (m : ℕ → ℕ) (p len : ℕ) : ℕ → ℕ :=
  fun i => if p ≤ i ∧ i < p + len then 0 else m i

private def scratch (m : ℕ → ℕ) (p left acc last : ℕ) : ℕ → ℕ :=
  fun i => if i=2 then 0 else if i=3 then 1 else if i=4 then p else if i=5 then left else
    if i=6 then acc else if i=7 then last else m i

private theorem fetch (head suffix : List Instr) (slot : ℕ) (hs : slot < 12) :
    (program head suffix)[head.length + slot]? = (block head.length)[slot]? := by
  unfold program
  rw [List.getElem?_append_left (by simpa [block] using Nat.add_lt_add_left hs head.length)]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private theorem intervalTotal_succ (m : ℕ → ℕ) (p l : ℕ) :
    intervalTotal m p (l+1) =
      m p + intervalTotal (Function.update m p 0) (p+1) l := by
  unfold intervalTotal
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnp : p + 1 + k ≠ p := by omega
  rw [Function.update_of_ne hnp]
  congr 1
  omega

private theorem cleared_succ (m : ℕ → ℕ) (p l : ℕ) :
    cleared (Function.update m p 0) (p+1) l = cleared m p (l+1) := by
  funext i
  by_cases hip : i = p
  · subst i
    simp [cleared]
  · by_cases h : p+1 ≤ i ∧ i < p+1+l
    · have h' : p ≤ i ∧ i < p+(l+1) := by omega
      simp [cleared, h, h']
    · have h' : ¬ (p ≤ i ∧ i < p+(l+1)) := by omega
      simp only [cleared, if_neg h, if_neg h', Function.update_of_ne hip]

private theorem exec_setup (head suffix : List Instr) (m : ℕ → ℕ) :
    run (program head suffix) ⟨head.length, m⟩ 5 =
      ⟨head.length+5, scratch m (m 0) (m 1) 0 (m 7)⟩ := by
  have h0 := fetch head suffix 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [run, step, h0, fetch head suffix 1 (by decide), fetch head suffix 2 (by decide),
    fetch head suffix 3 (by decide), fetch head suffix 4 (by decide), block,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  congr 1
  funext i
  by_cases hi : i < 8
  · interval_cases i <;> simp [scratch, Function.update]
  · have hne (j : ℕ) (hj : j < 8) : i ≠ j := by omega
    simp [scratch, Function.update, hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
      hne 5 (by decide), hne 6 (by decide), hne 7 (by decide)]

private theorem exec_step (head suffix : List Instr) (m : ℕ → ℕ)
    (p left acc last : ℕ) (hp : 8 ≤ p) :
    run (program head suffix) ⟨head.length+5, scratch m p (left+1) acc last⟩ 7 =
      ⟨head.length+5, scratch (Function.update m p 0) (p+1) left (acc+m p) (m p)⟩ := by
  have hn (j : ℕ) (hj : j < 8) : p ≠ j := by omega
  have hn' (j : ℕ) (hj : j < 8) : j ≠ p := Ne.symm (hn j hj)
  simp [run, step, fetch head suffix 5 (by decide), fetch head suffix 6 (by decide),
    fetch head suffix 7 (by decide), fetch head suffix 8 (by decide),
    fetch head suffix 9 (by decide), fetch head suffix 10 (by decide), fetch head suffix 11 (by decide),
    block, scratch, Function.update, hn 2 (by decide), hn 3 (by decide), hn 4 (by decide),
    hn 5 (by decide), hn 6 (by decide), hn 7 (by decide), hn' 2 (by decide), hn' 3 (by decide),
    hn' 4 (by decide), hn' 5 (by decide), hn' 6 (by decide), hn' 7 (by decide)]
  funext i
  by_cases hi : i < 8
  · interval_cases i <;> simp [scratch, Function.update, hn' 0 (by decide), hn' 1 (by decide),
      hn' 2 (by decide), hn' 3 (by decide), hn' 4 (by decide), hn' 5 (by decide),
      hn' 6 (by decide), hn' 7 (by decide)]
  · have hd (j : ℕ) (hj : j < 8) : i ≠ j := by omega
    simp [scratch, Function.update, hd 2 (by decide), hd 3 (by decide), hd 4 (by decide),
      hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]

private theorem exec_loop (head suffix : List Instr) (m : ℕ → ℕ) (p len acc last : ℕ) (hp : 8 ≤ p) :
    ∃ last', run (program head suffix) ⟨head.length+5, scratch m p len acc last⟩ (7*len) =
      ⟨head.length+5, scratch (cleared m p len) (p+len) 0 (acc+intervalTotal m p len) last'⟩ := by
  induction len generalizing m p acc last with
  | zero =>
    refine ⟨last, ?_⟩
    have h : cleared m p 0 = m := by
      funext i
      have hin : ¬ (p ≤ i ∧ i < p+0) := by omega
      simp [cleared, hin]
    simp [run, h, intervalTotal]
  | succ len ih =>
    rw [show 7*(len+1)=7+7*len by omega, run_add, exec_step head suffix m p len acc last hp]
    obtain ⟨a, ha⟩ := ih (Function.update m p 0) (p+1) (acc+m p) (m p) (by omega)
    refine ⟨a, ?_⟩
    rw [ha, cleared_succ, intervalTotal_succ]
    congr 2 <;> omega

private theorem exec_exit (head suffix : List Instr) (m : ℕ → ℕ) (p acc last : ℕ) :
    run (program head suffix) ⟨head.length+5, scratch m p 0 acc last⟩ 1 =
      ⟨head.length+12, scratch m p 0 acc last⟩ := by
  simp [run, step, fetch head suffix 5 (by decide), block, scratch]

/-- The loop clears the contiguous table and accumulates all its old values. -/
theorem drain_value (head suffix : List Instr) (m : ℕ → ℕ) (hp : 8 ≤ m 0) :
    let p := m 0
    let len := m 1
    let out := run (program head suffix) ⟨head.length,m⟩ (6+7*len)
    out.pc = head.length+12 ∧ out.mem 6 = intervalTotal m p len ∧
      (∀ i < 2, out.mem i = m i) ∧
      (∀ i, p ≤ i → i < p+len → out.mem i = 0) ∧
      ∀ i, 8 ≤ i → (i < p ∨ p+len ≤ i) → out.mem i = m i := by
  dsimp only
  rw [show 6+7*m 1 = 5+(7*m 1+1) by omega, run_add, exec_setup, run_add]
  obtain ⟨last, hlast⟩ := exec_loop head suffix m (m 0) (m 1) 0 (m 7) hp
  rw [hlast, exec_exit]
  refine ⟨rfl, by simp [scratch], ?_, ?_, ?_⟩
  · intro i hi
    have h : ¬ (m 0 ≤ i ∧ i < m 0+m 1) := by omega
    have hn (j : ℕ) (hj : 2 ≤ j) : i ≠ j := by omega
    simp only [scratch, cleared, if_neg h, if_neg (hn 2 (by decide)), if_neg (hn 3 (by decide)),
      if_neg (hn 4 (by decide)), if_neg (hn 5 (by decide)), if_neg (hn 6 (by decide)), if_neg (hn 7 (by decide))]
  · intro i hpi hlen
    have hne (j : ℕ) (hj : j < 8) : i ≠ j := by omega
    simp [scratch, cleared, hpi, hlen, hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide)]
  · intro i hi h
    have hne (j : ℕ) (hj : j < 8) : i ≠ j := by omega
    have hnot : ¬ (m 0 ≤ i ∧ i < m 0+m 1) := by omega
    simp [scratch, cleared, hnot, hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide)]

end CountingLinExt33.RAMDrainTable

#print axioms CountingLinExt33.RAMDrainTable.drain_value

namespace CountingLinExt33.RAMDrainTable

open MinrankTW CountingLinExt33.RAMFootprint

private theorem bits_le {x B : ℕ} (h : x ≤ B) : logLen x ≤ logLen B :=
  Nat.add_le_add_right (Nat.size_le_size h) 1

private theorem one_le_bits (B : ℕ) : 1 ≤ logLen B := Nat.succ_le_succ (Nat.zero_le _)

private theorem cost_setup (head suffix : List Instr) (m : ℕ → ℕ) (B : ℕ)
    (hB : head.length + 12 ≤ B) (h0B : m 0 ≤ B) (h1B : m 1 ≤ B) :
    runCost (program head suffix) ⟨head.length, m⟩ 5 ≤ 35 * logLen B := by
  have hf := fetch head suffix 0 (by decide)
  simp only [Nat.add_zero] at hf
  have hreg (i : ℕ) (hi : i < 8) : logLen i ≤ logLen B := bits_le (by omega)
  have hr0 := hreg 0 (by decide)
  have hr1 := hreg 1 (by decide)
  have hr2 := hreg 2 (by decide)
  have hr3 := hreg 3 (by decide)
  have hr4 := hreg 4 (by decide)
  have hr5 := hreg 5 (by decide)
  have hr6 := hreg 6 (by decide)
  have hr7 := hreg 7 (by decide)
  have hbase := bits_le h0B
  have hlen := bits_le h1B
  have hone := one_le_bits B
  simp [runCost, stepCost, step, hf, fetch head suffix 1 (by decide),
    fetch head suffix 2 (by decide), fetch head suffix 3 (by decide),
    fetch head suffix 4 (by decide), block, Function.update]
  omega

private theorem cost_step (head suffix : List Instr) (m : ℕ → ℕ) (p left acc last B : ℕ)
    (hp : 8 ≤ p) (hB : head.length+12 ≤ B) (hptr : p+(left+1) ≤ B)
    (htotal : acc+m p ≤ B) :
    runCost (program head suffix) ⟨head.length+5, scratch m p (left+1) acc last⟩ 7 ≤
      49 * logLen B := by
  have hn (j : ℕ) (hj : j < 8) : p ≠ j := by omega
  have hn' (j : ℕ) (hj : j < 8) : j ≠ p := Ne.symm (hn j hj)
  have hreg (i : ℕ) (hi : i < 8) : logLen i ≤ logLen B := bits_le (by omega)
  have hr0 := hreg 0 (by decide)
  have hr1 := hreg 1 (by decide)
  have hr2 := hreg 2 (by decide)
  have hr3 := hreg 3 (by decide)
  have hr4 := hreg 4 (by decide)
  have hr5 := hreg 5 (by decide)
  have hr6 := hreg 6 (by decide)
  have hr7 := hreg 7 (by decide)
  have hjump : logLen (head.length+12) ≤ logLen B := bits_le hB
  have hback : logLen (head.length+5) ≤ logLen B := bits_le (by omega)
  have haddr : logLen p ≤ logLen B := bits_le (by omega)
  have haddr' : logLen (p+1) ≤ logLen B := bits_le (by omega)
  have hleft : logLen left ≤ logLen B := bits_le (by omega)
  have hleft' : logLen (left+1) ≤ logLen B := bits_le (by omega)
  have hval : logLen (m p) ≤ logLen B := bits_le (by omega)
  have hsum : logLen (acc + m p) ≤ logLen B := bits_le htotal
  have hacc : logLen acc ≤ logLen B := bits_le (by omega)
  have hunit := one_le_bits B
  simp [runCost, stepCost, step, fetch head suffix 5 (by decide), fetch head suffix 6 (by decide),
    fetch head suffix 7 (by decide), fetch head suffix 8 (by decide), fetch head suffix 9 (by decide),
    fetch head suffix 10 (by decide), fetch head suffix 11 (by decide), block, scratch,
    Function.update, hn 2 (by decide), hn 3 (by decide), hn 4 (by decide),
    hn 5 (by decide), hn 6 (by decide), hn 7 (by decide), hn' 2 (by decide), hn' 3 (by decide),
    hn' 4 (by decide), hn' 5 (by decide), hn' 6 (by decide), hn' 7 (by decide)]
  omega

private theorem cost_loop (head suffix : List Instr) (m : ℕ → ℕ) (p len acc last B : ℕ)
    (hp : 8 ≤ p) (hB : head.length+12 ≤ B) (hptr : p+len ≤ B)
    (htotal : acc+intervalTotal m p len ≤ B) :
    runCost (program head suffix) ⟨head.length+5, scratch m p len acc last⟩ (7*len) ≤
      49 * len * logLen B := by
  induction len generalizing m p acc last with
  | zero => simp [runCost]
  | succ len ih =>
    have hs : acc + m p + intervalTotal (Function.update m p 0) (p+1) len ≤ B := by
      simpa only [intervalTotal_succ, Nat.add_assoc] using htotal
    have hstep := cost_step head suffix m p len acc last B hp hB hptr (by omega)
    have hrest := ih (Function.update m p 0) (p+1) (acc+m p) (m p)
      (by omega) (by omega) hs
    rw [show 7*(len+1)=7+7*len by omega, runCost_add, exec_step head suffix m p len acc last hp]
    calc
      _ ≤ 49*logLen B + 49*len*logLen B := Nat.add_le_add hstep hrest
      _ = 49*(len+1)*logLen B := by ring

private theorem cost_exit (head suffix : List Instr) (m : ℕ → ℕ) (p acc last B : ℕ)
    (hB : head.length+12 ≤ B) :
    runCost (program head suffix) ⟨head.length+5,scratch m p 0 acc last⟩ 1 ≤
      7 * logLen B := by
  have h0 : logLen 0 ≤ logLen B := bits_le (Nat.zero_le _)
  have h5 : logLen 5 ≤ logLen B := bits_le (by omega)
  have h12 := bits_le hB
  have hunit := one_le_bits B
  simp [runCost, stepCost, fetch head suffix 5 (by decide), block, scratch]
  omega

/-- With a bound on the interval endpoint and total, all operands fit the
same logarithmic word bound throughout the block. -/
theorem drain_cost (head suffix : List Instr) (m : ℕ → ℕ) (B : ℕ)
    (hp : 8 ≤ m 0) (hB : head.length+12 ≤ B)
    (hptr : m 0+m 1 ≤ B) (hsum : intervalTotal m (m 0) (m 1) ≤ B) :
    runCost (program head suffix) ⟨head.length,m⟩ (6+7*m 1) ≤
      (42+49*m 1) * logLen B := by
  have hsetup := cost_setup head suffix m B hB (by omega) (by omega)
  have hloop := cost_loop head suffix m (m 0) (m 1) 0 (m 7) B hp hB hptr
    (by simpa only [Nat.zero_add] using hsum)
  obtain ⟨last,hstate⟩ := exec_loop head suffix m (m 0) (m 1) 0 (m 7) hp
  rw [show 6+7*m 1 = 5+(7*m 1+1) by omega, runCost_add, exec_setup, runCost_add, hstate]
  have he := cost_exit head suffix (cleared m (m 0) (m 1)) (m 0+m 1)
    (0+intervalTotal m (m 0) (m 1)) last B hB
  calc
    _ ≤ 35*logLen B + (49*(m 1)*logLen B + 7*logLen B) :=
      Nat.add_le_add hsetup (Nat.add_le_add hloop he)
    _ = (42+49*m 1)*logLen B := by ring

end CountingLinExt33.RAMDrainTable

#print axioms CountingLinExt33.RAMDrainTable.drain_cost

end

section -- RAMDrainTarget


open MinrankTW
open scoped BigOperators

namespace CountingLinExt33

theorem ram_drain_checked :
    ∃ drain : ℕ → List Instr, (∀ e, (drain e).length = 12) ∧
    ∀ (head suffix : List Instr) (m : ℕ → ℕ) (B : ℕ),
      8 ≤ m 0 → head.length + 12 ≤ B → m 0 + m 1 ≤ B →
      (∑ i ∈ Finset.range (m 1), m (m 0 + i)) ≤ B →
      let prog := (head ++ drain head.length) ++ suffix
      let o := run prog ⟨head.length,m⟩ (6+7*m 1)
      o.pc = head.length + 12 ∧ o.mem 6 = (∑ i ∈ Finset.range (m 1), m (m 0 + i)) ∧
      (∀ i < 2, o.mem i = m i) ∧
      (∀ i, m 0 ≤ i → i < m 0 + m 1 → o.mem i = 0) ∧
      (∀ i, 8 ≤ i → (i < m 0 ∨ m 0 + m 1 ≤ i) → o.mem i = m i) ∧
      runCost prog ⟨head.length,m⟩ (6+7*m 1) ≤ (42+49*m 1)*logLen B := by
  refine ⟨RAMDrainTable.block, fun e => rfl, ?_⟩
  intro head suffix m B hp hprog hend hsum
  have H := RAMDrainTable.drain_value head suffix m hp
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2,
    RAMDrainTable.drain_cost head suffix m B hp hprog hend hsum⟩

end CountingLinExt33

end

namespace CountingLinExt33

theorem _root_.solution :
    ∃ drain : ℕ → List Instr, (∀ e, (drain e).length = 12) ∧
    ∀ (head suffix : List Instr) (m : ℕ → ℕ) (B : ℕ),
      8 ≤ m 0 → head.length + 12 ≤ B → m 0 + m 1 ≤ B →
      (∑ i ∈ Finset.range (m 1), m (m 0 + i)) ≤ B →
      let prog := (head ++ drain head.length) ++ suffix
      let o := run prog ⟨head.length,m⟩ (6+7*m 1)
      o.pc = head.length + 12 ∧ o.mem 6 = (∑ i ∈ Finset.range (m 1), m (m 0 + i)) ∧
      (∀ i < 2, o.mem i = m i) ∧
      (∀ i, m 0 ≤ i → i < m 0 + m 1 → o.mem i = 0) ∧
      (∀ i, 8 ≤ i → (i < m 0 ∨ m 0 + m 1 ≤ i) → o.mem i = m i) ∧
      runCost prog ⟨head.length,m⟩ (6+7*m 1) ≤ (42+49*m 1)*logLen B := CountingLinExt33.ram_drain_checked

end CountingLinExt33
