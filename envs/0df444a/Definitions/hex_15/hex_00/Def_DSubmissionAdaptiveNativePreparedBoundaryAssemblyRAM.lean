-- Prove2me | Definitions.hex_15.hex_00.Def_DSubmissionAdaptiveNativePreparedBoundaryAssemblyRAM
-- name    : DSubmissionAdaptiveNativePreparedBoundaryAssemblyRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:21:53.174119+00:00
-- url     : https://prove2.me/theorems/150044b1-6f71-5e85-bb4a-c3afe0c311bb
-- title:
--   D module Submission.AdaptiveNative.PreparedBoundaryAssemblyRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_92.hex_a2.Def_DSubmissionAdaptiveNativePreparedGradeBoundaryRAM
import Definitions.hex_02.hex_4f.Def_DSubmissionAdaptiveNativeRectangleIncidenceDirectoryRAM
import Definitions.hex_6b.hex_5a.Def_DSubmissionAdaptiveNativeTapeConcatRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Assemble a physical boundary from its prepared rectangles

Each rectangle arrives with its local destination labels in executor
order. The planner attaches the generated rectangle and local label
addresses, then compacts those incidences for each global label.
-/

namespace AdaptiveDFT.PreparedBoundaryAssemblyRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open PreparedGradeBoundaryRAM (Rect Plan)
open RectangleIncidenceDirectoryRAM (Record Records)
open TapeConcatRAM (prefixTape)
noncomputable section

abbrev Fragment := p Rect (a w)
abbrev Fragments := a Fragment
abbrev Header := p (p w (p w w)) (a w)
abbrev Input := p Header Fragments
abbrev Layer := p w (a w)

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)

def labels (P : Fragments.T) (i : ℕ) := (P.look i Fragment.blank).2
def rows (P : Fragments.T) := Tape.tab P.len fun i => Tape.tab (labels P i).len fun j =>
  ((labels P i).look j 0,(i,j))
def records (P : Fragments.T) : Records.T := prefixTape Record.blank (rows P) P.len
def pieces (P : Fragments.T) := Tape.tab P.len fun i => (P.look i Fragment.blank).1

def entry : Prog false (p Layer w) Record :=
  (get (snd (.atom .fst)) (.atom .snd)).fork ((fst (.atom .fst)).fork (.atom .snd))
def pick : Prog false (p Fragments w) Layer :=
  (Code.atom .snd).fork (snd (get (.atom .fst) (.atom .snd)))
def emitLayer : Prog false Layer Records := .tab (len (.atom .snd)) entry
def allRows : Prog false Fragments (a Records) := .tab (.atom .len) (pick.comp emitLayer)
def makeRecords : Prog false Fragments Records := allRows.comp TapeConcatRAM.flatten
def makePieces : Prog false Fragments (a Rect) := .tab (.atom .len) (fst (get (.atom .fst) (.atom .snd)))
def width : Prog false Input w := fst (fst (.atom .fst))
def header : Prog false Input (p (p w w) (a w)) :=
  (snd (fst (.atom .fst))).fork (snd (.atom .fst))
def directory : Prog false Input RectangleBankAccumulationRAM.Directory :=
  (width.fork ((.atom .snd : Prog false Input Fragments).comp makeRecords)).comp RectangleIncidenceDirectoryRAM.build

def compile : Prog false Input Plan :=
  (fst header).fork ((snd header).fork (directory.fork ((.atom .snd : Prog false Input Fragments).comp makePieces)))

def output (W B V : ℕ) (id : Tape ℕ) (P : Fragments.T) : Plan.T :=
  ((B,V),id,RectangleIncidenceDirectoryRAM.image W (records P),pieces P)

theorem rows_at (P : Fragments.T) (i : ℕ) (hi : i<P.len) :
    (rows P).look i (Tape.empty _) = Tape.tab (labels P i).len (fun j => ((labels P i).look j 0,(i,j))) :=
  by simp [rows,Tape.look_tab,hi]

theorem records_len (P : Fragments.T) : (records P).len=∑ j ∈ range P.len, (labels P j).len := by
  rw [records,TapeConcatRAM.prefix_len]
  exact sum_congr rfl fun i hi => by rw [rows_at P i (mem_range.mp hi)]; rfl

theorem record_origin (P : Fragments.T) (s : ℕ) (hs : s<(records P).len) :
    ∃ i<P.len, ∃ j<(labels P i).len, (records P).look s Record.blank=((labels P i).look j 0,(i,j)) := by
  obtain ⟨i,hi,j,hj,he⟩ := TapeConcatRAM.prefix_index Record.blank (rows P) hs
  have hp := TapeConcatRAM.prefix_read Record.blank (rows P) hi hj
  rw [rows_at P i hi] at hj hp
  change j<(labels P i).len at hj
  refine ⟨i,hi,j,hj,?_⟩
  rw [records,he,hp,Tape.look_tab,if_pos hj]

theorem label_le (P : Fragments.T) (i : ℕ) (hi : i<P.len) : (labels P i).len≤(records P).len := by
  rw [records_len]
  exact single_le_sum (f:=fun j => (labels P j).len) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

theorem records_ok (P : Fragments.T) :
    let N := (records P).len
    (run makeRecords P).OK (records P) (200*(N+1)*(P.len+1)) (N+P.len+3) := by
  let N := (records P).len
  let C := N+P.len+3
  have hP : P.len≤C := by unfold C; omega
  have hL : (run (.atom .len : Prog false Fragments w) P).OK P.len 1 C := Bill.word_ok hP
  have hr (i : ℕ) (hi : i<P.len) : (run (pick.comp emitLayer) (P,i)).OK
      (Tape.tab (labels P i).len (fun j => ((labels P i).look j 0,(i,j)))) (65*(N+1)) C := by
    let S := labels P i
    have hb : S.len≤N := label_le P i hi
    have hS : S.len≤C := hb.trans (by unfold C; omega)
    have ha : (run pick (P,i)).OK (i,S) 16 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [pick,get,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hl : (run (len (.atom .snd) : Prog false Layer w) (i,S)).OK S.len 3 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hS]
    have hm (j : ℕ) (_hj : j<S.len) : (run entry ((i,S),j)).OK (S.look j 0,(i,j)) 30 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [entry,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    exact (seq ha (tabulate _ entry (i,S) S.len 3 30 C _ hS hl hm)).mono (by omega) le_rfl
  have hRows := tabulate (.atom .len) (pick.comp emitLayer) P P.len 1 _ C _ hP hL hr
  have hF := TapeConcatRAM.flatten_ok (t:=Record) (rows P)
  change (run (TapeConcatRAM.flatten (t:=Record)) (rows P)).OK (records P) (100*(N+1)*(P.len+1)) C at hF
  have hb := seq hRows hF
  change (run makeRecords P).OK _ _ _ at hb
  refine hb.mono ?_ le_rfl
  change _≤200*(N+1)*(P.len+1)
  ring_nf
  omega

theorem compile_ok (W B V : ℕ) (id : Tape ℕ) (P : Fragments.T)
    (hlabels : ∀ i<P.len, ∀ j<(labels P i).len, (labels P i).look j 0<W) :
    let N := (records P).len
    (run compile (((W,B,V),id),P)).OK (output W B V id P)
      (500*(N+1)*(P.len+1)+500*(W+1)*(N+1)^2+200) (2*W+N+P.len+10) := by
  let N := (records P).len
  let C := 2*W+N+P.len+10
  let U : Input.T := (((W,B,V),id),P)
  have hP : P.len≤C := by unfold C; omega
  have hrec : ∀ i<(records P).len, ((records P).look i Record.blank).1<W := by
    intro i hi
    obtain ⟨d,hd,j,hj,he⟩ := record_origin P i hi
    rw [he]
    exact hlabels d hd j hj
  have hread : (run (.atom .snd : Prog false Input Fragments) U).OK P 1 C := Bill.one_ok P C
  have hw : (run width U).OK W 5 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [width,fst,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hR := seq hread ((records_ok P).mono le_rfl (show N+P.len+3≤C by unfold C; omega))
  have hD := (RectangleIncidenceDirectoryRAM.build_ok W W (records P) (fun i hi => (hrec i hi).le)).mono
    le_rfl (show W+W+N+6≤C by unfold C; omega)
  have hd := seq (pair hw hR) hD
  have hl : (run (.atom .len : Prog false Fragments w) P).OK P.len 1 C := Bill.word_ok hP
  have hc (i : ℕ) (_ : i<P.len) : (run (fst (get (.atom .fst) (.atom .snd))) (P,i)).OK
      (P.look i Fragment.blank).1 10 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [get,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hpc := seq hread (tabulate (.atom .len) _ P P.len 1 10 C _ hP hl hc)
  have hI : (run (snd header) U).OK id 15 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [header,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hB : (run (fst header) U).OK (B,V) 15 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [header,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  refine (pair hB (pair hI (pair hd hpc))).mono ?_ le_rfl
  change _≤500*(N+1)*(P.len+1)+500*(W+1)*(N+1)^2+200
  dsimp only [N]
  ring_nf
  omega

abbrev Both := p Header (p Fragments Fragments)

/-- Charged fragments precede free fragments in the common incidence
directory. The two suppliers need only agree on their global labels. -/
def compileBoth : Prog false Both Plan :=
  ((Code.atom .fst).fork ((.atom .snd : Prog false Both (p Fragments Fragments)).comp TapeConcatRAM.append)).comp compile

theorem compileBoth_ok (W B V : ℕ) (id : Tape ℕ) (S T : Fragments.T)
    (hS : ∀ i<S.len, ∀ j<(labels S i).len, (labels S i).look j 0<W)
    (hT : ∀ i<T.len, ∀ j<(labels T i).len, (labels T i).look j 0<W) :
    let P := TapeConcatRAM.appended Fragment.blank S T
    let N := (records P).len
    (run compileBoth (((W,B,V),id),S,T)).OK (output W B V id P)
      (500*(N+1)*(P.len+1)+500*(W+1)*(N+1)^2+80*(P.len+1)+205) (2*W+N+P.len+10) := by
  intro P N
  let C := 2*W+N+P.len+10
  let x : Both.T := (((W,B,V),id),S,T)
  have hP (i : ℕ) (hi : i<P.len) (j : ℕ) (hj : j<(labels P i).len) : (labels P i).look j 0<W := by
    by_cases h : i<S.len
    · have he : labels P i=labels S i := congrArg Prod.snd (TapeConcatRAM.appended_left _ _ _ i h)
      rw [he] at hj ⊢
      exact hS i h j hj
    · have ht : i-S.len<T.len := by change i<S.len+T.len at hi; omega
      have hsplit : S.len+(i-S.len)=i := Nat.add_sub_of_le (Nat.le_of_not_gt h)
      have he' := TapeConcatRAM.appended_right Fragment.blank S T (i-S.len) ht
      rw [hsplit] at he'
      have he : labels P i=labels T (i-S.len) := congrArg Prod.snd he'
      rw [he] at hj ⊢
      exact hT _ ht j hj
  have hs : (run (.atom .snd : Prog false Both (p Fragments Fragments)) x).OK (S,T) 1 C := Bill.one_ok _ _
  have hi : (run (.atom .fst : Prog false Both Header) x).OK ((W,B,V),id) 1 C := Bill.one_ok _ _
  have ha := (TapeConcatRAM.append_ok (t:=Fragment) S T).mono le_rfl
    (show S.len+T.len+2≤C by change P.len+2≤C; unfold C; omega)
  have H := seq (pair hi (seq hs ha)) (compile_ok W B V id P hP)
  exact H.mono (by dsimp only [N]; have he : S.len+T.len=P.len := rfl; rw [he]; omega) le_rfl

open RectangleBankAccumulationRAM (cell entries sumTo)

/-- Readout of the assembled boundary is the identity lane plus the exact
sum of the rectangle-local contributions indexed by the emitted records. -/
theorem boundary_value (h : Handler AdaptiveAxisPassRAM.ChildPort) (W B V : ℕ)
    (id : Tape ℕ) (P : Fragments.T) (U : MiddleGradeInjectionRAM.Data)
    (l r x : ℕ) (hl : l<W) (hr : r<B) (hx : x<V) :
    let D := RectangleIncidenceDirectoryRAM.image W (records P)
    let X := PreparedGradeBoundaryRAM.pieceImage h (pieces P) U
    let I := PreparedGradeBoundaryRAM.identityImage V id U
    let Y := PreparedGradeBoundaryRAM.image h B V id D (pieces P) U
    cell Y l r x = cell I l r x + ∑ i ∈ range (records P).len,
      let e := (records P).look i Record.blank
      if l=e.1 then cell (X.look e.2.1 (Tape.empty _)) e.2.2 r x else 0 := by
  intro D X I Y
  change cell (RectangleBankAccumulationRAM.output B V D X I) l r x = _
  have hD : l<D.len := hl
  unfold cell
  rw [RectangleBankAccumulationRAM.output,Tape.look_tab,if_pos hD,Tape.look_tab,if_pos hr,
    Tape.look_tab,if_pos hx]
  unfold sumTo
  apply congrArg (RectangleBankAccumulationRAM.cell I l r x+·)
  exact RectangleIncidenceDirectoryRAM.sum_image (records P) hl
    (fun e => RectangleBankAccumulationRAM.cell (X.look e.1 (Tape.empty _)) e.2 r x)

end
end AdaptiveDFT.PreparedBoundaryAssemblyRAM


