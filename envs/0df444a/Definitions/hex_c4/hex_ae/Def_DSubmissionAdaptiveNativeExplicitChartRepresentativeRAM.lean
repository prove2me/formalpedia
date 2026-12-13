-- Prove2me | Definitions.hex_c4.hex_ae.Def_DSubmissionAdaptiveNativeExplicitChartRepresentativeRAM
-- name    : DSubmissionAdaptiveNativeExplicitChartRepresentativeRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:58:59.775514+00:00
-- url     : https://prove2.me/theorems/c4ae685e-c02a-5c8d-b27f-c5f0994ec42d
-- title:
--   D module Submission.AdaptiveNative.ExplicitChartRepresentativeRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Omitted-letter representatives for explicit rectangle charts

The stored block has q-2 bits. Its canonical even representative has
the block parity at letter zero and zero at letter q-1. Adding the
all-ones word if needed makes any supplied omitted coordinate zero.
The RAM uses tapes throughout, including when q=2.
-/

namespace AdaptiveDFT.ExplicitChartRepresentativeRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open scoped BigOperators

noncomputable section

abbrev Input := p w (a w)
abbrev CountStep := p Input (p w w)
abbrev Counted := p Input w
abbrev RawInput := p Counted w
abbrev MaskInput := p Counted w
abbrev MaskCell := p MaskInput w

def prefixSum (z : Tape ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, z.look i 0

def raw (z : Tape ℕ) (s j : ℕ) : ℕ :=
  if j = 0 then s % 2 else if j < z.len + 1 then z.look (j - 1) 0 else 0

def omittedBit (o : ℕ) (z : Tape ℕ) (j : ℕ) : ℕ :=
  let s := prefixSum z z.len
  (raw z s j + raw z s o) % 2

def mask (o : ℕ) (z : Tape ℕ) : Tape ℕ := Tape.tab (z.len + 2) (omittedBit o z)

def op {s : Ty} (f : NOp) (x y : Prog false s w) : Prog false s w :=
  .comp (.fork x y) (.atom (.int f))

def length : Prog false Input w := .comp (.atom .snd) (.atom .len)
def addedBit : Prog false CountStep w :=
  .comp (.fork (.comp (.atom .fst) (.atom .snd)) (.comp (.atom .snd) (.atom .fst))) (.atom .look)
def nextSum : Prog false CountStep w :=
  op .add (.comp (.atom .snd) (.atom .snd)) addedBit
def sumBits : Prog false Input w := .loop length (.atom (.lit 0)) nextSum

def rawTape : Prog false RawInput (a w) :=
  .comp (.comp (.atom .fst) (.atom .fst)) (.atom .snd)
def rawLength : Prog false RawInput w := .comp rawTape (.atom .len)
def rawCount : Prog false RawInput w := .comp (.atom .fst) (.atom .snd)
def middleBit : Prog false RawInput w :=
  .comp (.fork rawTape (op .sub (.atom .snd) (.atom (.lit 1)))) (.atom .look)
def rawBit : Prog false RawInput w :=
  .ifz (.atom .snd)
    (op .mod rawCount (.atom (.lit 2)))
    (.ifz (op .lt (.atom .snd) (op .add rawLength (.atom (.lit 1))))
      (.atom (.lit 0)) middleBit)

def prepare : Prog false Counted MaskInput :=
  .fork (.atom .id) (.comp
    (.fork (.atom .id) (.comp (.atom .fst) (.atom .fst))) rawBit)
def maskLength : Prog false MaskInput w :=
  op .add (.comp (.comp (.atom .fst) (.atom .fst)) length) (.atom (.lit 2))
def cell : Prog false MaskCell w :=
  op .mod (op .add
    (.comp (.fork (.comp (.atom .fst) (.atom .fst)) (.atom .snd)) rawBit)
    (.comp (.atom .fst) (.atom .snd))) (.atom (.lit 2))

/-- Construct one full omitted-letter representative, including allocation. -/
def compile : Prog false Input (a w) :=
  .comp (.fork (.atom .id) sumBits) (.comp prepare (.tab maskLength cell))

def bitTape (z : Tape ℕ) : Prop := ∀ i < z.len, z.look i 0 ≤ 1

theorem prefixSum_le (z : Tape ℕ) (hz : bitTape z) (i : ℕ) (hi : i ≤ z.len) :
    prefixSum z i ≤ i := by
  unfold prefixSum
  calc
    _ ≤ ∑ _j ∈ range i, (1 : ℕ) :=
      sum_le_sum fun j hj => hz j ((mem_range.mp hj).trans_le hi)
    _ = _ := by simp

theorem sumBits_ok (o : ℕ) (z : Tape ℕ) (hz : bitTape z) (cap : ℕ)
    (hcap : z.len + 6 ≤ cap) :
    (run sumBits (o,z)).OK (prefixSum z z.len) (40 * (z.len + 1)) cap := by
  let f (i s : ℕ) := run nextSum ((o,z),(i,s))
  have hs (i : ℕ) (hi : i < z.len) :
      (f i (prefixSum z i)).OK (prefixSum z (i+1)) 32 cap := by
    have hsum := prefixSum_le z hz i hi.le
    unfold prefixSum at hsum
    have hentry := hz i hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [f, nextSum, addedBit, op, run, Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay,
        Bill.one, Bill.word, Ty.blank, prefixSum, sum_range_succ]
    omega
  have ht := Bill.native_steps_ok (v := prefixSum z) (f := f) (fun _ => 32) z.len cap (by omega) hs
  have hzero : (Bill.word 0).OK (prefixSum z 0) 1 cap := by
    simpa [prefixSum] using (Bill.word_ok (Nat.zero_le cap))
  have hlen : (run length (o,z)).OK z.len 3 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [length, run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word]
    omega
  let loop (n : ℕ) := (Bill.word 0).pass fun r => Bill.steps r f n
  have hl := hlen.pass (f := loop)
    (hzero.pass (f := fun r => Bill.steps r f z.len) ht)
  exact (hl.pay (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

theorem raw_le (z : Tape ℕ) (hz : bitTape z) (s j : ℕ) : raw z s j ≤ 1 := by
  unfold raw
  split
  · have := Nat.mod_lt s (by decide : 0 < 2)
    omega
  · split
    · apply hz
      omega
    · decide

theorem rawBit_ok (o : ℕ) (z : Tape ℕ) (hz : bitTape z) (s j cap : ℕ)
    (hs : s ≤ z.len) (hj : j < z.len + 2) (hcap : z.len + 6 ≤ cap) :
    (run rawBit (((o,z),s),j)).OK (raw z s j) 48 cap := by
  by_cases hj0 : j = 0 <;> by_cases hmid : j < z.len + 1
  all_goals
    have hentry : z.look (j - 1) 0 ≤ 1 := by
      by_cases hi : j - 1 < z.len
      · exact hz _ hi
      · rw [Tape.look_of_le _ _ (Nat.le_of_not_gt hi)]
        decide
    have hrem := Nat.mod_lt s (by decide : 0 < 2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [rawBit, rawTape, rawCount, rawLength, middleBit, op, raw, run, Code.run,
        Atom.run, NOp.run, Bill.pass, Bill.pay, Bill.one, Bill.word, Ty.blank, hj0, hmid]
    all_goals omega

theorem fork_ok {a : Bill α} {b : Bill β} {x : α} {y : β} {w₁ w₂ cap : ℕ}
    (ha : a.OK x w₁ cap) (hb : b.OK y w₂ cap) :
    (a.pass fun v => b.pass fun t => Bill.one (v,t)).OK (x,y) (w₁ + (w₂+1)) cap :=
  ha.pass (f := fun v => b.pass fun t => Bill.one (v,t))
    (hb.pass (f := fun t => Bill.one (x,t)) (Bill.one_ok (x,y) cap))

theorem prepare_ok (o : ℕ) (z : Tape ℕ) (hz : bitTape z) (s cap : ℕ)
    (ho : o < z.len + 2) (hs : s ≤ z.len) (hcap : z.len + 6 ≤ cap) :
    (run prepare ((o,z),s)).OK (((o,z),s),raw z s o) 60 cap := by
  let u : Counted.T := ((o,z),s)
  have hp : (run (.comp (.atom .fst) (.atom .fst) : Prog false Counted w) u).OK o 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hargs := fork_ok (Bill.one_ok u cap) hp
  have hbit := (hargs.pass (rawBit_ok o z hz s o cap hs ho hcap)).pay (t := 1) (Nat.zero_le cap)
  exact (fork_ok (Bill.one_ok u cap) hbit).mono (by decide) le_rfl

theorem tabMask_ok (o : ℕ) (z : Tape ℕ) (hz : bitTape z) (s cap : ℕ)
    (hs : s ≤ z.len) (hcap : z.len + 6 ≤ cap) :
    (run (.tab maskLength cell) (((o,z),s),raw z s o)).OK
      (Tape.tab (z.len+2) fun j => (raw z s j + raw z s o) % 2)
      (100 * (z.len+3)) cap := by
  let u : MaskInput.T := (((o,z),s),raw z s o)
  have hrow (j : ℕ) (hj : j < z.len + 2) :
      (run cell (u,j)).OK ((raw z s j + raw z s o) % 2) 80 cap := by
    have hp : (run (.comp (.atom .fst) (.atom .fst) : Prog false MaskCell Counted) (u,j)).OK
        ((o,z),s) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
    have hj' : (run (.atom .snd : Prog false MaskCell w) (u,j)).OK j 1 cap := Bill.one_ok _ _
    have hargs := fork_ok hp hj'
    have hgot := (hargs.pass (rawBit_ok o z hz s j cap hs hj hcap)).pay (t := 1) (Nat.zero_le cap)
    have hget : (run (.comp (.atom .fst) (.atom .snd) : Prog false MaskCell w) (u,j)).OK
        (raw z s o) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
    have hadd : (Bill.word (raw z s j + raw z s o)).OK (raw z s j + raw z s o) 1 cap :=
      Bill.word_ok (by have := raw_le z hz s j; have := raw_le z hz s o; omega)
    have ha := ((fork_ok hgot hget).pass (f := fun p => Bill.word (p.1+p.2)) hadd).pay
      (t := 1) (Nat.zero_le cap)
    have hm : (Bill.word ((raw z s j + raw z s o)%2)).OK ((raw z s j + raw z s o)%2) 1 cap :=
      Bill.word_ok (by have := Nat.mod_lt (raw z s j + raw z s o) (by decide : 0 < 2); omega)
    have hr := ((fork_ok ha (Bill.word_ok (show 2 ≤ cap by omega))).pass
      (f := fun p => Bill.word (p.1%p.2)) hm).pay (t := 1) (Nat.zero_le cap)
    exact hr.mono (by decide) le_rfl
  have ht := Bill.tab_ok (fun _ => 80) (z.len+2) cap 0 (by omega) hrow
  have hlen : (run maskLength u).OK (z.len+2) 12 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [run, u, maskLength, length, op, Code.run, Atom.run,
      NOp.run, Bill.pass, Bill.pay, Bill.one, Bill.word]
    omega
  exact ((hlen.pass ht).pay (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

/-- The chart primitive works in linear time with linear index peaks,
including the parity pass and the empty stored block at q=2. -/
theorem compile_ok (o : ℕ) (z : Tape ℕ) (hz : bitTape z) (ho : o < z.len+2) :
    (run compile (o,z)).OK (mask o z) (350 * (z.len+3)) (z.len+6) := by
  let cap := z.len+6
  let s := prefixSum z z.len
  have hs : s ≤ z.len := prefixSum_le z hz _ le_rfl
  have hsum := sumBits_ok o z hz cap le_rfl
  have hprep := prepare_ok o z hz s cap ho hs le_rfl
  have htab := tabMask_ok o z hz s cap hs le_rfl
  have htail := (hprep.pass (f := run (.tab maskLength cell)) htab).pay
    (t := 1) (Nat.zero_le cap)
  have hrun := ((fork_ok (Bill.one_ok (o,z) cap) hsum).pass
    (f := run (.comp prepare (.tab maskLength cell))) htail).pay (t := 1) (Nat.zero_le cap)
  exact hrun.mono (by omega) le_rfl

theorem mask_omitted (o : ℕ) (z : Tape ℕ) (ho : o < z.len+2) :
    (mask o z).look o 0 = 0 := by
  simp only [mask, Tape.look_tab, if_pos ho, omittedBit]
  omega

abbrev Blocks := a Input

/-- Run the same inverse-block primitive on every coordinate of a chart. -/
def compileBlocks : Prog false Blocks (a (a w)) :=
  .tab (.atom .len) (.comp (.atom .look) compile)

theorem compileBlocks_ok (blocks : Blocks.T) (a : ℕ)
    (hblocks : ∀ i < blocks.len,
      let entry := blocks.look i (0, Tape.empty ℕ)
      entry.2.len = a ∧ bitTape entry.2 ∧ entry.1 < a+2) :
    (run compileBlocks blocks).OK
      (Tape.tab blocks.len fun i =>
        let entry := blocks.look i (0, Tape.empty ℕ)
        mask entry.1 entry.2)
      (360*(blocks.len+1)*(a+3)) (blocks.len+a+6) := by
  let cap := blocks.len+a+6
  let f := fun i => run (.comp (.atom .look) compile) (blocks,i)
  have hrow (i : ℕ) (hi : i < blocks.len) :
      (f i).OK (let u := blocks.look i (0, Tape.empty ℕ); mask u.1 u.2)
        (350*(a+3)+2) cap := by
    let u := blocks.look i (0, Tape.empty ℕ)
    obtain ⟨hl, hz, ho⟩ := hblocks i hi
    change u.2.len = a at hl
    have hc := compile_ok u.1 u.2 hz (by simpa only [hl] using ho)
    rw [hl] at hc
    have hu : (run (.atom .look : Prog false (p Blocks w) Input) (blocks,i)).OK u 1 cap :=
      Bill.one_ok _ _
    have hp := hu.pass (f := run compile) (hc.mono le_rfl (by dsimp [cap]; omega))
    exact (hp.pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl
  have ht := Bill.tab_ok (fun _ => 350*(a+3)+2) blocks.len cap (Tape.empty ℕ)
    (by dsimp [cap]; omega) hrow
  have hn : (Bill.word blocks.len).OK blocks.len 1 cap := Bill.word_ok (by dsimp [cap]; omega)
  apply ((hn.pass ht).pay (t := 1) (Nat.zero_le cap)).mono _ le_rfl
  simp only [sum_const, card_range, nsmul_eq_mul]
  nlinarith

end
end AdaptiveDFT.ExplicitChartRepresentativeRAM


