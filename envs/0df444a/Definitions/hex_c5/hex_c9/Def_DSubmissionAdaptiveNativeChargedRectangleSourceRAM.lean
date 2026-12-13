-- Prove2me | Definitions.hex_c5.hex_c9.Def_DSubmissionAdaptiveNativeChargedRectangleSourceRAM
-- name    : DSubmissionAdaptiveNativeChargedRectangleSourceRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:05:29.474657+00:00
-- url     : https://prove2.me/theorems/c5c9b707-9ed1-5f6d-a084-752519375339
-- title:
--   D module Submission.AdaptiveNative.ChargedRectangleSourceRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_26.hex_82.Def_DSubmissionAdaptiveNativeChargedRectangleBundlesRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Source preparation for one charged rectangle and query

A one-based grade rank selects an input row. Each rectangle label has
a signed gather chart into the common coordinates. Sum the selected
rows in those coordinates before any recursive fiber call. Missing
ranks share a zero row and leave the charged bundle's gate closed.
-/

namespace AdaptiveDFT.ChargedRectangleSourceRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort Signal)
open MiddleGradeInjectionRAM (Bank Data)
open ChargedRectangleBundlesRAM (Lane Batch)
noncomputable section

abbrev Descriptor := p w (a (p w w))
abbrev Source := p (a Descriptor) (Bank .left)
abbrev Input := p (p w (a w)) Source
abbrev Prepared := p Input Signal
abbrev Select := p Prepared w
abbrev RowArgs := p Select w
abbrev Cell := p RowArgs w
abbrev Step := p Cell (p w (c .left))

def fst {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .snd)
def len {s u : Ty} (x : Prog false s (a u)) := Code.comp x (.atom .len)
def get {s u : Ty} (x : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork x i) (.atom .look)
def sub {s : Ty} (i j : Prog false s w) := Code.comp (.fork i j) (.atom (.int .sub))

def width : Prog false Input w := fst (.atom .fst)
def widthAt : Prog false RowArgs w := .comp (fst (fst (.atom .fst))) width
def rank : Prog false Select w := get (snd (fst (fst (.atom .fst)))) (.atom .snd)
def config : Prog false Cell Input := fst (fst (fst (.atom .fst)))
def descriptors : Prog false Cell (a Descriptor) := fst (snd config)
def descAt : Prog false Step Descriptor :=
  get (.comp (.atom .fst) descriptors) (fst (.atom .snd))
def mapAt : Prog false Step (p w w) := get (snd descAt) (snd (.atom .fst))
def sourceRow : Prog false Step Signal :=
  get (get (snd (snd (.comp (.atom .fst) config))) (fst descAt))
    (sub (snd (fst (.atom .fst))) (.atom (.lit 1)))
def scalar : Prog false Step (c .left) := get sourceRow (fst mapAt)
def signed : Prog false Step (c .left) :=
  .ifz (snd mapAt) scalar (.comp (.fork (.atom (.cz .left)) scalar) (.atom (.sub .left)))
def addTerm : Prog false Step (c .left) :=
  .comp (.fork (snd (.atom .snd)) signed) (.atom (.add .left))
def sourceCell : Prog false Cell (c .left) :=
  .loop (len descriptors) (.atom (.cz .left)) addTerm
def sourceRowSum : Prog false RowArgs Signal := .tab widthAt sourceCell
def sourceLane : Prog false Select Lane :=
  .comp (.fork (.atom .id) rank)
    (.fork (.atom .snd) (.ifz (.atom .snd) (snd (fst (.atom .fst))) sourceRowSum))
def prepare : Prog false Input Prepared :=
  .fork (.atom .id) (.tab width (.atom (.cz .left)))
def rows : Prog false Prepared Batch :=
  .tab (len (snd (fst (.atom .fst)))) sourceLane

def source : Prog false Input Batch := .comp prepare rows

abbrev Descriptors := Tape Descriptor.T

def term (E : Descriptor.T) (U : Data) (k x : ℕ) : ℂ :=
  let p := E.2.look x (0,0)
  let y := (((U.look E.1 (Tape.empty _)).look (k-1) (Tape.empty _)).look p.1 0)
  if p.2 = 0 then y else -y
def scalarSum (E : Descriptors) (U : Data) (k x n : ℕ) : ℂ :=
  ∑ j ∈ range n, term (E.look j Descriptor.blank) U k x
def sumRow (V : ℕ) (E : Descriptors) (U : Data) (k : ℕ) : Tape ℂ :=
  Tape.tab V fun x => scalarSum E U k x E.len
def image (V : ℕ) (R : Tape ℕ) (E : Descriptors) (U : Data) : Batch.T :=
  Tape.tab R.len fun i =>
    let k := R.look i 0
    (k, if k = 0 then Tape.tab V (fun _ => 0) else sumRow V E U k)

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

set_option maxRecDepth 1024 in
theorem source_ok (V n : ℕ) (R : Tape ℕ) (E : Descriptors) (U : Data)
    (hR : ∀ i < R.len, R.look i 0 ≤ n) :
    (run source ((V,R),E,U)).OK (image V R E U)
      (440*(R.len+1)*(V+1)*(E.len+1)) (V+n+R.len+E.len+8) := by
  let cap := V+n+R.len+E.len+8
  let u : Input.T := ((V,R),E,U)
  let zero := Tape.tab V fun _ => (0 : ℂ)
  let p : Prepared.T := (u,zero)
  have hlen : (run width u).OK V 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [width, fst, run, Code.run, Atom.run, Bill.one, Bill.pay, Bill.pass]
  have hzero : (run (.tab width (.atom (.cz .left))) u).OK zero (12*(V+1)) cap := by
    have hr (i : ℕ) (_ : i < V) :
        (run (.atom (.cz .left) : Prog false (Ty.p Input w) (c .left)) (u,i)).OK 0 1 cap :=
      Bill.one_ok _ _
    have hz := Bill.tab_ok (fun _ => 1) V cap (0:ℂ) (by dsimp [cap]; omega) hr
    exact ((hlen.pass (f := fun k => Bill.tab k (0:ℂ) (fun i =>
      run (.atom (.cz .left) : Prog false (Ty.p Input w) (c .left)) (u,i))) hz).pay
        (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hp : (run prepare u).OK p (12*(V+1)+2) cap :=
    (pair (f := .atom .id) (x := u) (Bill.one_ok u cap) hzero).mono (by omega) le_rfl
  have laneOk (i : ℕ) (hi : i < R.len) :
      (run sourceLane (p,i)).OK ((image V R E U).look i Lane.blank)
        (390*(V+1)*(E.len+1)) cap := by
    let k := R.look i 0
    let q : RowArgs.T := ((p,i),k)
    have hk := hR i hi
    have hr : (run rank (p,i)).OK k 12 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [rank, p, u, get, fst, snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have cellOk (x : ℕ) (_ : x < V) :
        (run sourceCell (q,x)).OK (scalarSum E U k x E.len) (320*(E.len+1)) cap := by
      let f (j : ℕ) (y : ℂ) := run addTerm ((q,x),j,y)
      have stepOk (j : ℕ) (_ : j < E.len) :
          (f j (scalarSum E U k x j)).OK (scalarSum E U k x (j+1)) 270 cap := by
        have hk' : k-1 ≤ cap := by dsimp [k,cap]; omega
        by_cases hz : ((E.look j (0,Tape.empty _)).2.look x (0,0)).2 = 0 <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [f, addTerm, signed, scalar, sourceRow, descAt, mapAt, config, descriptors,
            q, p, u, get, fst, snd, sub, run, Code.run, Atom.run, NOp.run, Bill.one, Bill.word,
            Bill.pass, Bill.pay, Ty.blank, scalarSum, sum_range_succ, term, hz, add_assoc]
        all_goals try omega
      have hN : (run (len descriptors) (q,x)).OK E.len 20 cap := by
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          simp [len, descriptors, config, fst, snd, q, p, u, run, Code.run, Atom.run,
            Bill.one, Bill.word, Bill.pass, Bill.pay, cap]
        omega
      have hinit : (Bill.one (0:ℂ)).OK (scalarSum E U k x 0) 1 cap := by
        simpa [scalarSum] using Bill.one_ok (0:ℂ) cap
      have hsteps := Bill.native_steps_ok (v := scalarSum E U k x) (f := f) (fun _ => 270)
        E.len cap (by dsimp [cap]; omega) stepOk
      exact ((hN.pass (f := fun l => (Bill.one (0:ℂ)).pass fun y => Bill.steps y f l)
        (hinit.pass hsteps)).pay (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
    have hV : (run widthAt q).OK V 14 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [widthAt, width, fst, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hs := Bill.tab_ok (fun _ => 320*(E.len+1)) V cap (0:ℂ) (by dsimp [cap]; omega) cellOk
    have hsum : (run sourceRowSum q).OK (sumRow V E U k) (355*(V+1)*(E.len+1)) cap :=
      ((hV.pass (f := fun v => Bill.tab v (0:ℂ) (fun x => run sourceCell (q,x))) hs).pay
        (t := 1) (Nat.zero_le cap)).mono (by simp; nlinarith) le_rfl
    let hcond (b : ℕ) := if b = 0 then run (snd (fst (.atom .fst)) :
        Prog false RowArgs Signal) q else run sourceRowSum q
    have hout : (hcond k).OK (if k = 0 then zero else sumRow V E U k)
        (355*(V+1)*(E.len+1)) cap := by
      by_cases hz : k=0
      · have hb : (run (snd (fst (.atom .fst)) : Prog false RowArgs Signal) q).OK zero 5 cap := by
          refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
        simpa only [hcond, if_pos hz] using hb.mono (by nlinarith : 5 ≤ 355*(V+1)*(E.len+1)) le_rfl
      · simpa only [hcond, if_neg hz] using hsum
    have hbody : (run (.ifz (.atom .snd) (snd (fst (.atom .fst))) sourceRowSum) q).OK
        (if k=0 then zero else sumRow V E U k) (355*(V+1)*(E.len+1)+2) cap :=
      (((Bill.one_ok k cap).pass (f := hcond) hout).pay (t := 1) (Nat.zero_le cap)).mono
        (by omega) le_rfl
    have hargs := pair (f := (.atom .id : Prog false Select Select)) (x := (p,i)) (Bill.one_ok (p,i) cap) hr
    have h := seq hargs (pair (f := (.atom .snd : Prog false RowArgs w)) (x := q) (Bill.one_ok k cap) hbody)
    rw [image, Tape.look_tab, if_pos hi]
    exact h.mono (by nlinarith) le_rfl
  have hl : (run (len (snd (fst (.atom .fst))) : Prog false Prepared w) p).OK R.len 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, fst, snd, p, u, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay, cap]
    omega
  have htab := Bill.tab_ok (fun _ => 390*(V+1)*(E.len+1)) R.len cap Lane.blank
    (by dsimp [cap]; omega) laneOk
  have himage : Tape.tab R.len (fun i => (image V R E U).look i Lane.blank) = image V R E U := by
    apply Tape.ext_look (by rfl : (Tape.tab R.len _).len = (image V R E U).len) Lane.blank
    intro i hi
    change i < R.len at hi
    rw [Tape.look_tab, if_pos hi]
  rw [himage] at htab
  have hr := (hl.pass (f := fun k => Bill.tab k Lane.blank (fun i => run sourceLane (p,i))) htab).pay
    (t := 1) (Nat.zero_le cap)
  exact (seq hp (g := rows) hr).mono
    (by simp only [sum_const, card_range, Nat.nsmul_eq_mul]; ring_nf; omega) le_rfl

theorem image_rank (V : ℕ) (R : Tape ℕ) (E : Descriptors) (U : Data) (i : ℕ) (hi : i < R.len) :
    (ChargedRectangleBundlesRAM.lane (image V R E U) i).1 = R.look i 0 := by
  simp [ChargedRectangleBundlesRAM.lane,image,Tape.look_tab,hi]

theorem image_width (V : ℕ) (R : Tape ℕ) (E : Descriptors) (U : Data) (i : ℕ) (hi : i < R.len) :
    (ChargedRectangleBundlesRAM.lane (image V R E U) i).2.len = V := by
  unfold ChargedRectangleBundlesRAM.lane image
  rw [Tape.look_tab, if_pos hi]
  dsimp only
  split <;> rfl

end
end AdaptiveDFT.ChargedRectangleSourceRAM


