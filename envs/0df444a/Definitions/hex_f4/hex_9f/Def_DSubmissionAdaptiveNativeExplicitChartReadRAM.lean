-- Prove2me | Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
-- name    : DSubmissionAdaptiveNativeExplicitChartReadRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:59:56.085697+00:00
-- url     : https://prove2.me/theorems/f49f031d-7f7f-54bd-9e20-d3bcfea23b0d
-- title:
--   D module Submission.AdaptiveNative.ExplicitChartReadRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_c4.hex_ae.Def_DSubmissionAdaptiveNativeExplicitChartRepresentativeRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Read a product chart from its anchor-adjusted blocks

The two common-plane bits are carried separately from the star tape.
The caller supplies the star tags in front-then-back order and has
already removed the head multiple of the anchor. -/

namespace AdaptiveDFT.ExplicitChartReadRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open ExplicitChartRepresentativeRAM
open scoped BigOperators

noncomputable section

abbrev Tags := a (p w w)
abbrev Masks := a (a w)
abbrev Args := p (p w w) (p Blocks Tags)
abbrev Prepared := p (p w w) (p Masks Tags)
abbrev Output := p (p w w) (a w)
abbrev Correction := p w Masks
abbrev CorrStep := p Correction (p w w)
abbrev StarCell := p Prepared w

def op {s : Ty} (f : NOp) (x y : Prog false s w) : Prog false s w :=
  .comp (.fork x y) (.atom (.int f))

def look {s t : Ty} (data : Prog false s (a t)) (i : Prog false s w) : Prog false s t :=
  .comp (.fork data i) (.atom .look)

def len {s t : Ty} (data : Prog false s (a t)) : Prog false s w := .comp data (.atom .len)

def maskAt : Prog false CorrStep (a w) :=
  look (.comp (.atom .fst) (.atom .snd)) (.comp (.atom .snd) (.atom .fst))

def correctStep : Prog false CorrStep w :=
  op .mod (op .add (.comp (.atom .snd) (.atom .snd)) (look maskAt (.atom (.lit 0)))) (.atom (.lit 2))

def correct : Prog false Correction w :=
  .loop (len (.atom .snd)) (.atom .fst) correctStep

def tags : Prog false Prepared Tags := .comp (.atom .snd) (.atom .snd)
def masks : Prog false Prepared Masks := .comp (.atom .snd) (.atom .fst)

def tagAt : Prog false StarCell (p w w) := look (.comp (.atom .fst) tags) (.atom .snd)
def star : Prog false StarCell w :=
  look (look (.comp (.atom .fst) masks) (.comp tagAt (.atom .fst))) (.comp tagAt (.atom .snd))

def readPrepared : Prog false Prepared Output :=
  .fork (.fork (.comp (.atom .fst) (.atom .fst))
    (.comp (.fork (.comp (.atom .fst) (.atom .snd)) masks) correct)) (.tab (len tags) star)

def prepare : Prog false Args Prepared :=
  .fork (.atom .fst) (.fork (.comp (.comp (.atom .snd) (.atom .fst)) compileBlocks)
    (.comp (.atom .snd) (.atom .snd)))

/-- Evaluate the inverse chart's common-plane bits and the ordered
star coordinates, using the numeric representative of each block. -/
def read : Prog false Args Output := .comp prepare readPrepared

def firstBit (bank : Tape (Tape ℕ)) (i : ℕ) : ℕ := (bank.look i (Tape.empty ℕ)).look 0 0

def correction (base : ℕ) (bank : Tape (Tape ℕ)) (n : ℕ) : ℕ :=
  (base + (∑ i ∈ range n, firstBit bank i)) % 2

def readStar (bank : Tape (Tape ℕ)) (layout : Tape (ℕ × ℕ)) (i : ℕ) : ℕ :=
  let tag := layout.look i (0,0)
  (bank.look tag.1 (Tape.empty ℕ)).look tag.2 0

def representatives (blocks : Blocks.T) : Tape (Tape ℕ) :=
  Tape.tab blocks.len fun i =>
    let entry := blocks.look i (0, Tape.empty ℕ)
    mask entry.1 entry.2

theorem fork_ok {a : Bill α} {b : Bill β} {x : α} {y : β} {w₁ w₂ cap : ℕ}
    (ha : a.OK x w₁ cap) (hb : b.OK y w₂ cap) :
    (a.pass fun v => b.pass fun t => Bill.one (v,t)).OK (x,y) (w₁ + (w₂+1)) cap :=
  ha.pass (f := fun v => b.pass fun t => Bill.one (v,t))
    (hb.pass (f := fun t => Bill.one (x,t)) (Bill.one_ok (x,y) cap))

theorem correct_ok (s : ℕ) (bank : Tape (Tape ℕ)) (cap : ℕ)
    (hs : s < 2) (hb : ∀ i < bank.len, firstBit bank i ≤ 1)
    (hcap : bank.len + 6 ≤ cap) :
    (run correct (s,bank)).OK (correction s bank bank.len) (70*(bank.len+1)) cap := by
  let f (i c : ℕ) := run correctStep ((s,bank),(i,c))
  have hbody (i : ℕ) (hi : i < bank.len) :
      (f i (correction s bank i)).OK (correction s bank (i+1)) 56 cap := by
    have hprev : correction s bank i < 2 := Nat.mod_lt _ (by decide)
    have hnew := hb i hi
    have hfirst : (bank.look i (Tape.empty ℕ)).look 0 0 = firstBit bank i := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [f, correctStep, maskAt, look, op, run, Code.run, Atom.run, NOp.run,
        Bill.pass, Bill.pay, Bill.one, Bill.word, Ty.blank, hfirst]
    · simp [correction, sum_range_succ, Nat.add_assoc]
    · omega
  have hloop := Bill.native_steps_ok (v := correction s bank) (f := f)
    (fun _ => 56) bank.len cap (by omega) hbody
  have hs₀ : (Bill.one s).OK (correction s bank 0) 1 cap := by
    simpa [correction, Nat.mod_eq_of_lt hs] using (Bill.one_ok s cap)
  have hn : (run (len (.atom .snd) : Prog false Correction w) (s,bank)).OK bank.len 3 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [len, run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word]
    omega
  have hh := (hn.pass (f := fun n => (Bill.one s).pass fun v => Bill.steps v f n)
    (hs₀.pass (f := fun v => Bill.steps v f bank.len) hloop)).pay (t := 1) (Nat.zero_le cap)
  exact hh.mono (by simp; omega) le_rfl

theorem readPrepared_ok (head second : ℕ) (bank : Tape (Tape ℕ))
    (layout : Tape (ℕ × ℕ)) (cap : ℕ)
    (hs : second < 2) (hb : ∀ i < bank.len, firstBit bank i ≤ 1)
    (hcap : bank.len + layout.len + 6 ≤ cap) :
    (run readPrepared ((head,second),(bank,layout))).OK
      ((head,correction second bank bank.len), Tape.tab layout.len (readStar bank layout))
      (100*(bank.len+layout.len+2)) cap := by
  let u : Prepared.T := ((head,second),(bank,layout))
  have hcast : bank.len + 6 ≤ cap := by omega
  have hhead : (run (.comp (.atom .fst) (.atom .fst) : Prog false Prepared w) u).OK head 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hsnd : (run (.comp (.atom .fst) (.atom .snd) : Prog false Prepared w) u).OK second 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hm : (run masks u).OK bank 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [masks, run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hc := ((fork_ok hsnd hm).pass (f := run correct)
    (correct_ok second bank cap hs hb hcast)).pay (t := 1) (Nat.zero_le cap)
  have hplane := fork_ok hhead hc
  have hstar (i : ℕ) (hi : i < layout.len) : (run star (u,i)).OK (readStar bank layout i) 56 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [star, tagAt, look, tags, masks, u, run, Code.run, Atom.run,
      Bill.pass, Bill.pay, Bill.one, Ty.blank, readStar, Tape.empty]
  have hsLen : (run (len tags) u).OK layout.len 5 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [len, tags, u, run, Code.run, Atom.run,
      Bill.pass, Bill.pay, Bill.one, Bill.word]
    omega
  have ht := Bill.tab_ok (fun _ => 56) layout.len cap 0 (by omega) hstar
  have hstars := (hsLen.pass ht).pay (t := 1) (Nat.zero_le cap)
  exact (fork_ok hplane hstars).mono (by simp; omega) le_rfl

theorem read_ok (head second : ℕ) (blocks : Blocks.T) (layout : Tape (ℕ × ℕ))
    (a : ℕ) (hs : second < 2)
    (hblocks : ∀ i < blocks.len,
      let entry := blocks.look i (0, Tape.empty ℕ)
      entry.2.len = a ∧ bitTape entry.2 ∧ entry.1 < a+2) :
    (run read ((head,second),(blocks,layout))).OK
      ((head, correction second (representatives blocks) blocks.len),
        Tape.tab layout.len (readStar (representatives blocks) layout))
      (500*(blocks.len+1)*(a+3) + 120*(layout.len+1))
      (blocks.len+a+layout.len+6) := by
  let cap := blocks.len+a+layout.len+6
  let u : Args.T := ((head,second),(blocks,layout))
  let bank := representatives blocks
  have hblocksRead : (run (.comp (.atom .snd) (.atom .fst) : Prog false Args Blocks) u).OK
      blocks 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have htags : (run (.comp (.atom .snd) (.atom .snd) : Prog false Args Tags) u).OK layout 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hcompile := (compileBlocks_ok blocks a hblocks).mono le_rfl (show _ ≤ cap by dsimp [cap]; omega)
  have hbank := (hblocksRead.pass (f := run compileBlocks) hcompile).pay (t := 1) (Nat.zero_le cap)
  have hprepare := fork_ok (Bill.one_ok (head,second) cap) (fork_ok hbank htags)
  have hbit (i : ℕ) (hi : i < bank.len) : firstBit bank i ≤ 1 := by
    change i < blocks.len at hi
    simp only [firstBit, bank, representatives, Tape.look_tab, if_pos hi, mask, omittedBit]
    have hh := Nat.mod_lt (raw (blocks.look i (0,Tape.empty ℕ)).2
      (prefixSum (blocks.look i (0,Tape.empty ℕ)).2 (blocks.look i (0,Tape.empty ℕ)).2.len) 0 +
      raw (blocks.look i (0,Tape.empty ℕ)).2
        (prefixSum (blocks.look i (0,Tape.empty ℕ)).2 (blocks.look i (0,Tape.empty ℕ)).2.len)
        (blocks.look i (0,Tape.empty ℕ)).1) (by decide : 0 < 2)
    simp only [Nat.zero_lt_succ, ite_true]
    omega
  have hread := readPrepared_ok head second bank layout cap hs hbit (by dsimp [cap, bank, representatives]; omega)
  have hr := (hprepare.pass (f := run readPrepared) hread).pay (t := 1) (Nat.zero_le cap)
  exact hr.mono (by dsimp [cap, bank, representatives]; nlinarith) le_rfl

/-! ## Read directly from packed physical bits

The order of each physical tape is the common plane followed by the
stored block bits. Only the anchor tape, omitted letters, and order of
the star slots are supplied by chart setup. -/

abbrev Raw := p w (p (a w) (p (a w) (p (a w) Tags)))
abbrev RawRow := p Raw w
abbrev RawCell := p RawRow w

def rawData : Prog false Raw (a w) := .comp (.atom .snd) (.atom .fst)
def rawAnchor : Prog false Raw (a w) := .comp (.comp (.atom .snd) (.atom .snd)) (.atom .fst)
def rawLayout : Prog false Raw (p (a w) Tags) :=
  .comp (.comp (.atom .snd) (.atom .snd)) (.atom .snd)
def headBit : Prog false Raw w := look rawData (.atom (.lit 0))

def adjustAt {s : Ty} (args : Prog false s Raw) (idx : Prog false s w) : Prog false s w :=
  op .mod
    (op .add (look (.comp args rawData) idx)
      (op .mul (.comp args headBit) (look (.comp args rawAnchor) idx)))
    (.atom (.lit 2))

def blockCell : Prog false RawCell w :=
  adjustAt (.comp (.atom .fst) (.atom .fst))
    (op .add (.atom (.lit 2))
      (op .add (op .mul (.comp (.atom .fst) (.atom .snd))
        (.comp (.comp (.atom .fst) (.atom .fst)) (.atom .fst))) (.atom .snd)))

def blockRow : Prog false RawRow (p w (a w)) :=
  .fork (look (.comp (.comp (.atom .fst) rawLayout) (.atom .fst)) (.atom .snd))
    (.tab (.comp (.atom .fst) (.atom .fst)) blockCell)

def adjust : Prog false Raw Args :=
  .fork (.fork headBit (adjustAt (.atom .id) (.atom (.lit 1))))
    (.fork (.tab (len (.comp rawLayout (.atom .fst))) blockRow)
      (.comp rawLayout (.atom .snd)))

/-- The full inverse chart read, with anchor subtraction included. -/
def readPacked : Prog false Raw Output := .comp adjust read

def adjustedBit (x anchor : Tape ℕ) (i : ℕ) :=
  (x.look i 0 + x.look 0 0 * anchor.look i 0) % 2

def packedBlocks (a : ℕ) (x anchor omitted : Tape ℕ) : Blocks.T :=
  Tape.tab omitted.len fun i =>
    (omitted.look i 0, Tape.tab a fun j => adjustedBit x anchor (2 + (i*a+j)))

theorem readPacked_ok (a : ℕ) (x anchor omitted : Tape ℕ) (layout : Tape (ℕ × ℕ))
    (hxlen : x.len = omitted.len*a+2) (halen : anchor.len = x.len)
    (hx : bitTape x) (ha : bitTape anchor) (ho : ∀ i < omitted.len, omitted.look i 0 < a+2) :
    let bank := representatives (packedBlocks a x anchor omitted)
    (run readPacked (a,x,anchor,omitted,layout)).OK
      ((x.look 0 0, correction (adjustedBit x anchor 1) bank omitted.len),
        Tape.tab layout.len (readStar bank layout))
      (1000*(omitted.len+1)*(a+3) + 120*(layout.len+1))
      (x.len+omitted.len+a+layout.len+10) := by
  let cap := x.len+omitted.len+a+layout.len+10
  let raw : Raw.T := (a,x,anchor,omitted,layout)
  let L := omitted.len
  let blocks := packedBlocks a x anchor omitted
  have hsize : x.len = L*a+2 := hxlen
  have hzero := hx 0 (by omega)
  have hx1 := hx 1 (by omega)
  have ha1 := ha 1 (by omega)
  have hhead : (run headBit raw).OK (x.look 0 0) 15 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [raw, headBit, rawData, look, run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word]
  have hsecond : (run (adjustAt (.atom .id) (.atom (.lit 1))) raw).OK
      (adjustedBit x anchor 1) 100 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [raw, adjustAt, headBit, rawData, rawAnchor, look, op, run, Code.run, Atom.run,
        NOp.run, Bill.pass, Bill.pay, Bill.one, Bill.word, Ty.blank]
    have hmul : x.look 0 0 * anchor.look 1 0 ≤ 1 :=
      (Nat.mul_le_mul hzero ha1).trans_eq (by decide)
    omega
  have hlen : (run (len (.comp rawLayout (.atom .fst))) raw).OK L 12 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [raw, len, rawLayout, run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word]
    all_goals omega
  have ht : (run (.comp rawLayout (.atom .snd)) raw).OK layout 8 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [raw, rawLayout, run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hrow (i : ℕ) (hi : i < L) :
      (run blockRow (raw,i)).OK
        (omitted.look i 0, Tape.tab a fun j => adjustedBit x anchor (2 + (i*a+j)))
        (180*(a+1)) cap := by
    have hc (j : ℕ) (hj : j < a) : (run blockCell ((raw,i),j)).OK
        (adjustedBit x anchor (2 + (i*a+j))) 156 cap := by
      have hp : i*a+j < L*a := by
        have hle := Nat.mul_le_mul_right a (show i+1 ≤ L by omega)
        rw [Nat.add_mul, one_mul] at hle
        omega
      have hxj := hx (2+(i*a+j)) (by omega)
      have haj := ha (2+(i*a+j)) (by omega)
      have hmul : x.look 0 0 * anchor.look (2+(i*a+j)) 0 ≤ 1 :=
        (Nat.mul_le_mul hzero haj).trans_eq (by decide)
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [raw, blockCell, adjustAt, headBit, rawData, rawAnchor, look, op, run, Code.run,
          Atom.run, NOp.run, Bill.pass, Bill.pay, Bill.one, Bill.word, Ty.blank]
      all_goals omega
    have htab := Bill.tab_ok (fun _ => 156) a cap 0 (by dsimp [cap]; omega) hc
    have hl : (run (.comp (.atom .fst) (.atom .fst) : Prog false RawRow w) (raw,i)).OK a 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
    have hout := (hl.pass htab).pay (t := 1) (Nat.zero_le cap)
    have homit : (run (look (.comp (.comp (.atom .fst) rawLayout) (.atom .fst)) (.atom .snd))
        (raw,i)).OK (omitted.look i 0) 20 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [raw, rawLayout, look, run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
    exact (fork_ok homit hout).mono (by simp; omega) le_rfl
  have htab := Bill.tab_ok (fun _ => 180*(a+1)) L cap (0, Tape.empty ℕ)
    (by dsimp [cap,L]; omega) hrow
  have hbank := (hlen.pass htab).pay (t := 1) (Nat.zero_le cap)
  have hadj := fork_ok (fork_ok hhead hsecond) (fork_ok hbank ht)
  have hbatch : ∀ i < blocks.len,
      let entry := blocks.look i (0, Tape.empty ℕ)
      entry.2.len = a ∧ bitTape entry.2 ∧ entry.1 < a+2 := by
    intro i hi
    have h : i < omitted.len := hi
    simp only [blocks, packedBlocks, Tape.look_tab, if_pos h]
    exact ⟨rfl, fun j hj => by
      change j < a at hj
      rw [Tape.look_tab, if_pos hj]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)), ho i h⟩
  have hrd := (read_ok (x.look 0 0) (adjustedBit x anchor 1) blocks layout a
    (Nat.mod_lt _ (by decide)) hbatch).mono le_rfl (show L+a+layout.len+6 ≤ cap by dsimp [cap,L]; omega)
  have hf := (hadj.pass (f := run read) hrd).pay (t := 1) (Nat.zero_le cap)
  exact hf.mono (by simp [L,blocks,packedBlocks]; nlinarith) le_rfl

end
end AdaptiveDFT.ExplicitChartReadRAM


