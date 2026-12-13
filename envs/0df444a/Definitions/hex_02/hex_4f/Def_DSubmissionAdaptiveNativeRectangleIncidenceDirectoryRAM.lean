-- Prove2me | Definitions.hex_02.hex_4f.Def_DSubmissionAdaptiveNativeRectangleIncidenceDirectoryRAM
-- name    : DSubmissionAdaptiveNativeRectangleIncidenceDirectoryRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:20:36.150953+00:00
-- url     : https://prove2.me/theorems/024f8a4c-522b-5c71-bb7d-0d9dc8aec04d
-- title:
--   D module Submission.AdaptiveNative.RectangleIncidenceDirectoryRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Prepare the compact rectangle incidence directory

The input lists global destination labels alongside local rectangle
references. Setup compacts those records for each global label. The
prepared directory is reused across every scalar coordinate of the
destination grade. Setup depends on integer records alone.
-/

namespace AdaptiveDFT.RectangleIncidenceDirectoryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Finset
open RectangleBankAccumulationRAM (Reference Directory)
noncomputable section

abbrev Record := p w Reference
abbrev Records := a Record
abbrev Input := p w Records
abbrev Append := p (a Reference) Reference
abbrev Label := p Records w
abbrev Step := p Label (p w (a Reference))
abbrev Update := p (p w Record) (a Reference)

def fst {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .snd)
def len {s u : Ty} (x : Prog false s (a u)) := Code.comp x (.atom .len)
def get {s u : Ty} (x : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork x i) (.atom .look)
def op {s : Ty} (f : NOp) (x y : Prog false s w) :=
  Code.comp (.fork x y) (.atom (.int f))

def oldLen : Prog false Append w := len (.atom .fst)
def append : Prog false Append (a Reference) :=
  .tab (op .add oldLen (.atom (.lit 1)))
    (.ifz (op .lt (.atom .snd) (.comp (.atom .fst) oldLen))
      (snd (.atom .fst)) (get (fst (.atom .fst)) (.atom .snd)))

def prepareStep : Prog false Step Update :=
  .fork (.fork (snd (.atom .fst)) (get (fst (.atom .fst)) (fst (.atom .snd)))) (snd (.atom .snd))
def labelWord : Prog false Update w := fst (.atom .fst)
def recordWord : Prog false Update w := fst (snd (.atom .fst))
def update : Prog false Update (a Reference) :=
  .ifz (op .add (op .sub labelWord recordWord) (op .sub recordWord labelWord))
    (.comp (.fork (.atom .snd) (snd (snd (.atom .fst)))) append) (.atom .snd)
def oneLabel : Prog false Label (a Reference) :=
  .loop (len (.atom .fst)) (.tab (.atom (.lit 0)) (.fork (.atom (.lit 0)) (.atom (.lit 0))))
    (.comp prepareStep update)

/-- Build one compact list of incidences per global destination label. -/
def build : Prog false Input Directory :=
  .tab (.atom .fst) (.comp (.fork (snd (.atom .fst)) (.atom .snd)) oneLabel)

def pushed (T : Tape (ℕ×ℕ)) (e : ℕ×ℕ) :=
  Tape.tab (T.len+1) fun i => if i<T.len then T.look i (0,0) else e

def kept (X : Records.T) (l : ℕ) : ℕ → Tape (ℕ×ℕ)
  | 0 => Tape.empty _
  | n+1 =>
    let T := kept X l n
    let e := X.look n Record.blank
    if l=e.1 then pushed T e.2 else T

theorem kept_length_le (X : Records.T) (l n : ℕ) : (kept X l n).len ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold kept
    dsimp only
    split
    · simp [pushed,ih]
    · omega

def image (W : ℕ) (X : Records.T) : Directory.T :=
  Tape.tab W fun l => kept X l X.len

theorem pushed_read (T : Tape (ℕ×ℕ)) (e : ℕ×ℕ) {i : ℕ} (hi : i<T.len) :
    (pushed T e).look i (0,0) = T.look i (0,0) := by
  simp [pushed,Tape.look_tab,hi,show i<T.len+1 by omega]

/-- The checked compact incidence directory visits each input record
for the requested label once and in its original order. -/
theorem sum_kept {A : Type*} [AddCommMonoid A] (X : Records.T) (l n : ℕ) (f : ℕ×ℕ → A) :
    (∑ j ∈ range (kept X l n).len, f ((kept X l n).look j (0,0))) =
      ∑ i ∈ range n, if l=(X.look i Record.blank).1 then f (X.look i Record.blank).2 else 0 := by
  induction n with
  | zero =>
    change (∑ j ∈ range 0, f ((Tape.empty (ℕ×ℕ)).look j (0,0)))=∑ i ∈ range 0, _
    simp
  | succ n ih =>
    rw [sum_range_succ,kept]
    by_cases h : l=(X.look n Record.blank).1
    · rw [if_pos h,if_pos h]
      change (∑ j ∈ range ((kept X l n).len+1), f ((pushed (kept X l n) (X.look n Record.blank).2).look j (0,0))) = _
      rw [sum_range_succ]
      congr 1
      · rw [←ih]
        exact sum_congr rfl fun i hi => congrArg f (pushed_read _ _ (mem_range.mp hi))
      · simp [pushed,Tape.look_tab]
    · rw [if_neg h,if_neg h,add_zero,ih]

theorem sum_image {A : Type*} [AddCommMonoid A] (X : Records.T) {W l : ℕ} (hl : l<W) (f : ℕ×ℕ → A) :
    let D := (image W X).look l (Tape.empty _)
    (∑ j ∈ range D.len, f (D.look j (0,0))) =
      ∑ i ∈ range X.len, if l=(X.look i Record.blank).1 then f (X.look i Record.blank).2 else 0 := by
  dsimp only
  rw [image,Tape.look_tab,if_pos hl]
  exact sum_kept X l X.len f

theorem kept_length (X : Records.T) (l n : ℕ) :
    (kept X l n).len = ∑ i ∈ range n, if l = (X.look i Record.blank).1 then 1 else 0 := by
  induction n with
  | zero => simp [kept, Tape.empty]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : l = (X.look n Record.blank).1
    · simp only [kept, if_pos h, pushed, Tape.len_tab, ih]
    · simp only [kept, if_neg h, ih, add_zero]

theorem incidenceCount_image (W : ℕ) (X : Records.T)
    (hX : ∀ i < X.len, (X.look i Record.blank).1 < W) :
    RectangleBankAccumulationRAM.incidenceCount (image W X) = X.len := by
  change (∑ l ∈ range W, ((image W X).look l (Tape.empty _)).len) = X.len
  calc
    _ = ∑ l ∈ range W, ∑ i ∈ range X.len, if l = (X.look i Record.blank).1 then 1 else 0 := by
      apply sum_congr rfl
      intro l hl
      rw [image, Tape.look_tab, if_pos (mem_range.mp hl), kept_length]
    _ = X.len := by
      rw [sum_comm]
      calc
        _ = ∑ _i ∈ range X.len, 1 := by
          apply sum_congr rfl
          intro i hi
          rw [sum_ite_eq', if_pos (mem_range.mpr (hX i (mem_range.mp hi)))]
        _ = _ := by simp

theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem append_ok (T : Tape (ℕ×ℕ)) (e : ℕ×ℕ) (cap : ℕ) (hc : T.len+2 ≤ cap) :
    (run append (T,e)).OK (pushed T e) (70*(T.len+2)) cap := by
  let n : Prog false Append w := op .add oldLen (.atom (.lit 1))
  let f : Prog false (p Append w) Reference :=
    .ifz (op .lt (.atom .snd) (.comp (.atom .fst) oldLen))
      (snd (.atom .fst)) (get (fst (.atom .fst)) (.atom .snd))
  have hn : (run n (T,e)).OK (T.len+1) 9 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [n, op, oldLen, len, run, Code.run, Atom.run, NOp.run, Bill.word, Bill.one, Bill.pay, Bill.pass]
    omega
  have hf (i : ℕ) (_ : i < T.len+1) : (run f ((T,e),i)).OK
      (if i<T.len then T.look i (0,0) else e) 35 cap := by
    by_cases h : i<T.len <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [f, h, op, oldLen, len, snd, fst, get, run, Code.run, Atom.run, NOp.run,
        Bill.word, Bill.one, Bill.pay, Bill.pass, Ty.blank] <;> omega
  have ht := Bill.tab_ok (fun _ => 35) (T.len+1) cap (0,0) (by omega) hf
  exact ((hn.pass (f := fun l => Bill.tab l (0,0) (fun i => run f ((T,e),i))) ht).pay
    (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

set_option maxHeartbeats 1500000 in
theorem label_ok (W B : ℕ) (X : Records.T) (l : ℕ) (hl : l < W)
    (hX : ∀ i<X.len, (X.look i Record.blank).1 ≤ B) :
    (run oneLabel (X,l)).OK (kept X l X.len) (300*(X.len+1)^2) (W+B+X.len+6) := by
  let cap := W+B+X.len+6
  let f (i : ℕ) (v : Tape (ℕ×ℕ)) := run (.comp prepareStep update) ((X,l),i,v)
  have hb (i : ℕ) (hi : i<X.len) : (f i (kept X l i)).OK (kept X l (i+1))
      (200*(X.len+1)) cap := by
    let e := X.look i Record.blank
    let T := kept X l i
    let y : Update.T := ((l,e),T)
    have he : e.1 ≤ B := hX i hi
    have hT : T.len ≤ i := kept_length_le X l i
    have hp : (run prepareStep ((X,l),i,T)).OK y 20 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [prepareStep, fst, snd, get, run, Code.run,
        Atom.run, Bill.one, Bill.pay, Bill.pass]
    let test := op .add (op .sub labelWord recordWord) (op .sub recordWord labelWord)
    have hdiff : l-e.1+(e.1-l) ≤ W+B :=
      Nat.add_le_add ((Nat.sub_le ..).trans hl.le) ((Nat.sub_le ..).trans he)
    have htest : (run test y).OK (l-e.1+(e.1-l)) 38 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [test, op, labelWord, recordWord, fst, snd,
        y, run, Code.run, Atom.run, NOp.run, Bill.word, Bill.one, Bill.pay, Bill.pass]
      dsimp [cap]
      omega
    let yes : Prog false Update (a Reference) := .comp (.fork (.atom .snd) (snd (snd (.atom .fst)))) append
    let branch (r : ℕ) := if r=0 then run yes y else Bill.one T
    have hg : (branch (l-e.1+(e.1-l))).OK (kept X l (i+1)) (100*(X.len+1)) cap := by
      by_cases heq : l=e.1
      · have hz : l-e.1+(e.1-l)=0 := by omega
        have hs : (run (.fork (.atom .snd) (snd (snd (.atom .fst))) :
            Prog false Update Append) y).OK (T,e.2) 8 cap := by
          refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, run, Code.run, Atom.run, Bill.one, Bill.pay, Bill.pass]
        change (if l-e.1+(e.1-l) = 0 then run yes y else Bill.one T).OK
          (if l=e.1 then pushed T e.2 else T) _ cap
        rw [if_pos hz, if_pos heq]
        have hlimit : T.len+2 ≤ X.len+1 := by omega
        have hpeak : T.len+2 ≤ cap := hlimit.trans (by dsimp [cap]; omega)
        exact (seq hs (append_ok T e.2 cap hpeak)).mono (by omega) le_rfl
      · have hz : l-e.1+(e.1-l)≠0 := by omega
        change (if l-e.1+(e.1-l) = 0 then run yes y else Bill.one T).OK
          (if l=e.1 then pushed T e.2 else T) _ cap
        rw [if_neg hz, if_neg heq]
        exact (Bill.one_ok T cap).mono (by omega) le_rfl
    have hh : (run update y).OK (kept X l (i+1)) (38+(100*(X.len+1))+1) cap :=
      (htest.pass (f := branch) hg).pay (Nat.zero_le cap)
    exact (seq hp hh).mono (by omega) le_rfl
  have hsteps := Bill.native_steps_ok (v := kept X l) (f := f) (fun _ => 200*(X.len+1))
    X.len cap (by dsimp [cap]; omega) hb
  have hlen : (run (len (.atom .fst) : Prog false Label w) (X,l)).OK X.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, run, Code.run, Atom.run, Bill.word, Bill.one, Bill.pay, Bill.pass]
    dsimp [cap]
    omega
  let init : Prog false Label (a Reference) := .tab (.atom (.lit 0)) (.fork (.atom (.lit 0)) (.atom (.lit 0)))
  have hempty : Tape.tab 0 (fun _ => (0,0)) = Tape.empty (ℕ×ℕ) := by
    apply Tape.ext_look (by rfl) (0,0)
    intro i hi
    change i < 0 at hi
    omega
  have hinit : (run init (X,l)).OK (kept X l 0) 4 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [init, run, Code.run, Atom.run, Bill.tab, Bill.sow, Bill.steps, Bill.word,
      Bill.one, Bill.pay, Bill.pass, kept, hempty, Ty.blank]
  have h := (hlen.pass (f := fun n => (run init (X,l)).pass fun t => Bill.steps t f n)
    (hinit.pass hsteps)).pay (t := 1) (Nat.zero_le cap)
  exact h.mono (by simp; nlinarith) le_rfl

set_option maxHeartbeats 450000 in
theorem build_ok (W B : ℕ) (X : Records.T)
    (hX : ∀ i<X.len, (X.look i Record.blank).1 ≤ B) :
    (run build (W,X)).OK (image W X) (400*(W+1)*(X.len+1)^2) (W+B+X.len+6) := by
  let cap := W+B+X.len+6
  let row : Prog false (p Input w) (a Reference) :=
    .comp (.fork (snd (.atom .fst)) (.atom .snd)) oneLabel
  let ordinary := (X.len+1)^2
  have hrow (l : ℕ) (hl : l<W) :
      (run row ((W,X),l)).OK
      (kept X l X.len) (320*ordinary) cap := by
    have hp : (run (.fork (snd (.atom .fst)) (.atom .snd) : Prog false (p Input w) Label)
        ((W,X),l)).OK (X,l) 5 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, run, Code.run, Atom.run, Bill.one, Bill.pay, Bill.pass]
    have hs : 0 < ordinary := by dsimp [ordinary]; positivity
    have hn : 5+300*ordinary+1 ≤ 320*ordinary := by omega
    exact (seq hp (label_ok W B X l hl hX)).mono hn le_rfl
  have htab := Bill.tab_ok (fun _ => 320*ordinary) W cap (Tape.empty (ℕ×ℕ))
    (by dsimp [cap]; omega) hrow
  let table (n : ℕ) := Bill.tab n (Tape.empty (ℕ×ℕ)) (fun l => run row ((W,X),l))
  have h : (run build (W,X)).OK (image W X)
      (1+(1+∑ i ∈ range W, (320*ordinary+3) + (1+W))+1) cap :=
    ((Bill.one_ok W cap).pass (f := table) htab).pay (t := 1) (Nat.zero_le cap)
  have htime : 1+(1+∑ i ∈ range W, (320*ordinary+3) + (1+W))+1 ≤ 400*(W+1)*ordinary := by
    simp only [sum_const, card_range, Nat.nsmul_eq_mul]
    have hs : 0 < ordinary := by dsimp [ordinary]; positivity
    have hw : W ≤ W * ordinary := Nat.le_mul_of_pos_right _ hs
    have hsmall : (4:ℕ) ≤ 400*ordinary := by omega
    ring_nf at *
    omega
  exact h.mono htime le_rfl

end
end AdaptiveDFT.RectangleIncidenceDirectoryRAM


