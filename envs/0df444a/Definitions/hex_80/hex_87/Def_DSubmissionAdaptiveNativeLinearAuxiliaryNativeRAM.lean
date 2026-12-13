-- Prove2me | Definitions.hex_80.hex_87.Def_DSubmissionAdaptiveNativeLinearAuxiliaryNativeRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryNativeRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:06:33.100532+00:00
-- url     : https://prove2.me/theorems/80870019-3d7d-5533-8ad6-c816f96a4b2e
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryNativeRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_14.hex_a4.Def_DSubmissionAdaptiveNativeLinearAuxiliaryCanonicalRAM
import Definitions.hex_65.hex_50.Def_DSubmissionAdaptiveNativeLinearAuxiliaryGramRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Read the native primal and dual label columns in the chosen canonical chart

Input consists of ordinary label words and anchor/star/slot metadata. The
native frame compiler produces primal vectors and dual Gram covectors.
The Gram conversion provides the other representation before either
canonical orientation reads the physical vector. -/
namespace AdaptiveDFT.LinearAuxiliaryNativeRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames AdaptiveProductChart
open AdaptiveLabelFrames.RAM (layout pack)
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearCanonicalLabelRAM (Slot)
noncomputable section

abbrev Meta := LinearAuxiliaryCanonicalRAM.Meta
abbrev Bits := Ty.a w
abbrev Cells := Ty.a (p w w)
abbrev FrameTable := Ty.a Cells
abbrev Input := p Meta Bits
abbrev Ready := p Meta FrameTable
abbrev Column := p Meta Cells
abbrev BitPair := p Bits Bits
abbrev Data := Ty.a Bits
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (Ty.a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def blockWidth {t : Ty} (m : Prog false t Meta) := fst (fst m)
def frameArgs : Prog false Input Preparation.Input := (blockWidth (.atom .fst)).fork (.atom .snd)
def ready : Prog false Input Ready := .fork (.atom .fst) (frameArgs.comp Preparation.compile)
def select (dual : Bool) : Prog false Cells Bits :=
  let entry : Prog false (p Cells w) (p w w) := get (.atom .fst) (.atom .snd)
  .tab (.atom .len) (if dual then snd entry else fst entry)
def liftColumn (dual : Bool) : Prog false (p Meta Bits) LinearAuxiliaryCanonicalRAM.Input :=
  let other := ((blockWidth (.atom .fst)).fork (.atom .snd)).comp (LinearAuxiliaryGramRAM.convert dual)
  .fork (.atom .fst) (if dual then other.fork (.atom .snd) else (Code.atom .snd).fork other)
def fetch : Prog false (p Ready w) Column :=
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) (op .add (.atom .snd) (lit 1)))
def readOne (dualChart dualNative : Bool) : Prog false Column Bits :=
  ((Code.fork (.atom .fst) ((.atom .snd : Prog false Column Cells).comp (select dualNative))).comp
    (liftColumn dualNative)).comp (LinearAuxiliaryCanonicalRAM.read dualChart)
def count : Prog false Ready w := op .sub (len (.atom .snd)) (lit 1)
def bank (dualChart dualNative : Bool) : Prog false Ready Data := .tab count (fetch.comp (readOne dualChart dualNative))
def generate (dualChart : Bool) : Prog false Input (p Data Data) :=
  ready.comp ((bank dualChart false).fork (bank dualChart true))

abbrev width (L a : ℕ) := L*a+1
def native {L a : ℕ} (ha : Even a) (v : Anchors L a) (j : Fin (width L a)) (dualNative : Bool) : Ambient L a :=
  let lab := label v
  let e := (layout L a) j.succ
  if dualNative then dual ha lab (unit e) else primal lab (gram lab) (unit e)
def directory {L a n d : ℕ} (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o)
    (s : Fin d → Slot n) (dualChart dualNative : Bool) : Tape (Tape ℕ) :=
  ⟨width L a, fun j => let x := native ha v j dualNative
    LinearCanonicalLabelRAM.flat order s (if dualChart then LinearAuxiliaryCanonicalRAM.pairing A o x else coordinates A o x)⟩
def CellWork (L a n d : ℕ) :=
  LinearAuxiliaryCanonicalRAM.ReadWork L a n d + 130*(L*a+3)*(a+1)+120
def Work (L a n d : ℕ) :=
  480*(L*a+L+3)+256*(L*a+3)^2+2*(width L a+1)*(CellWork L a n d +80)+80
def Cap (L a n d : ℕ) := LinearAuxiliaryCanonicalRAM.ReadCap L a n d

def frames {L a : ℕ} (ha : Even a) (v : Anchors L a) : Tape (Tape (ℕ×ℕ)) :=
  let lab := label v
  let e := layout L a
  ⟨width L a+1,fun j => ⟨width L a+1, fun i =>
    ((primal lab (gram lab) (unit (e j)) (e i)).val,(gram (dual ha lab (unit (e j))) (e i)).val)⟩⟩

theorem selected {L a : ℕ} (x y : Ambient L a) (dual : Bool) (cap : ℕ) (hc : L*a+3≤cap) :
    let e := layout L a
    let V : Tape (ℕ×ℕ) := ⟨width L a+1,fun i => ((x (e i)).val,(y (e i)).val)⟩
    (run (select dual) V).OK (pack e (if dual then y else x)) (20*(L*a+3)) cap := by
  intro e V
  let Y := pack e (if dual then y else x)
  let entry (t : Bool) : Prog false (p Cells w) w :=
    if t then snd (get (.atom .fst) (.atom .snd)) else fst (get (.atom .fst) (.atom .snd))
  have hl : (run (.atom .len : Prog false Cells w) V).OK V.len 1 cap := Bill.word_ok (by change L*a+1+1≤cap; omega)
  have hrow (i : ℕ) (hi : i<V.len) : (run (entry dual) (V,i)).OK (Y.look i 0) 10 cap := by
    have h1 : V.look i (0,0)=((x (e ⟨i,hi⟩)).val,(y (e ⟨i,hi⟩)).val) := Tape.look_of_lt _ _ hi
    rw [Tape.look_of_lt Y 0 hi]
    cases dual <;> refine ⟨?_,?_,?_,?_⟩ <;> simp [entry,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,h1,Y,pack]
  have ht := tabulate (.atom .len) (entry dual) V V.len 1 10 cap _ (by change L*a+1+1≤cap; omega) hl hrow
  have hh : Tape.tab V.len (fun i => Y.look i 0)=Y := by
    apply Tape.ext_look (by rfl) 0; intro i hi; change i<V.len at hi; rw [Tape.look_tab,if_pos hi]
  rw [hh] at ht
  exact ht.mono (by change _+_*(L*a+1+1)+4≤_; omega) le_rfl

theorem readOne_ok {L a n d : ℕ} (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o)
    (s : Fin d → Slot n) (dualChart dualNative : Bool) (j : Fin (width L a)) :
    let M := LinearAuxiliaryCanonicalRAM.metaWords A o order s
    let W := (frames ha v).pos j.succ
    (run (readOne dualChart dualNative) (M,W)).OK
      ((directory ha v A o order s dualChart dualNative).pos j) (CellWork L a n d) (Cap L a n d) := by
  intro M W
  let cap := Cap L a n d
  let e := layout L a
  let p := primal (label v) (gram (label v)) (unit (e j.succ))
  let q := dual ha (label v) (unit (e j.succ))
  let t : Column.T := (M,W)
  have hc : L*a+2+a+6≤cap := by dsimp [cap,Cap,LinearAuxiliaryCanonicalRAM.ReadCap]; omega
  have hsel := selected p (gram q) dualNative cap (by omega)
  have hselected := seq (s:=Column) (x:=t) (f:=.atom .snd) (Bill.one_ok W cap) hsel
  have hm := pair (s:=Column) (x:=t) (f:=.atom .fst) (Bill.one_ok M cap) hselected
  let z := if dualNative then gram q else p
  let t' : (Ty.p Meta Bits).T := (M,pack e z)
  have hbw : (run (blockWidth (.atom .fst) : Prog false (Ty.p Meta Bits) w) t').OK a 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [blockWidth,fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have harg := pair hbw (g:=.atom .snd) (Bill.one_ok (pack e z) cap)
  have hother := seq harg (LinearAuxiliaryGramRAM.convert_ok dualNative z cap hc)
  have hsnd : (run (.atom .snd : Prog false (Ty.p Meta Bits) Bits) t').OK (pack e z) 1 cap := Bill.one_ok _ _
  have hfst : (run (.atom .fst : Prog false (Ty.p Meta Bits) Meta) t').OK M 1 cap := Bill.one_ok _ _
  cases dualNative with
  | false =>
    have hpair := pair hfst (pair hsnd hother)
    have hread := LinearAuxiliaryCanonicalRAM.read_ok ha A o p order s dualChart
    exact (seq (seq hm hpair) hread).mono (by unfold CellWork; ring_nf; omega) le_rfl
  | true =>
    simp only [z,ite_true] at hother
    rw [ungram_gram ha] at hother
    have hpair := pair hfst (pair hother hsnd)
    have hread := LinearAuxiliaryCanonicalRAM.read_ok ha A o q order s dualChart
    exact (seq (seq hm hpair) hread).mono (by unfold CellWork; ring_nf; omega) le_rfl

theorem generate_ok {L a n d : ℕ} (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o)
    (s : Fin d → Slot n) (dualChart : Bool) :
    (run (generate dualChart) (LinearAuxiliaryCanonicalRAM.metaWords A o order s,Preparation.letters v)).OK
      (directory ha v A o order s dualChart false,directory ha v A o order s dualChart true)
      (Work L a n d) (Cap L a n d) := by
  let M := LinearAuxiliaryCanonicalRAM.metaWords A o order s
  let F := frames ha v
  let x : Input.T := (M,Preparation.letters v)
  let y : Ready.T := (M,F)
  let cap := Cap L a n d
  have hc : L*a+2≤cap := by dsimp [cap,Cap,LinearAuxiliaryCanonicalRAM.ReadCap]; omega
  have hF : (run frameArgs x).OK (a,Preparation.letters v) 10 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [frameArgs,blockWidth,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hframes := (Preparation.compile_ok ha v).mono le_rfl (show Preparation.wordBound a L≤cap by dsimp [cap,Cap,LinearAuxiliaryCanonicalRAM.ReadCap]; omega)
  have hready := pair (s:=Input) (x:=x) (f:=.atom .fst) (Bill.one_ok M cap) (seq hF hframes)
  have hb (r : Bool) : (run (bank dualChart r) y).OK (directory ha v A o order s dualChart r)
      ((width L a+1)*(CellWork L a n d+80)) cap := by
    have hn : (run count y).OK (width L a) 10 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [count,len,op,lit,y,F,frames,width,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
      omega
    let D := directory ha v A o order s dualChart r
    have hrow (i : ℕ) (hi : i<width L a) : (run (fetch.comp (readOne dualChart r)) (y,i)).OK
        (D.look i (Tape.empty ℕ)) (CellWork L a n d+45) cap := by
      let j : Fin (width L a) := ⟨i,hi⟩
      have hr : F.look (i+1) (Tape.empty _)=F.pos j.succ := Tape.look_of_lt _ _ (Nat.succ_lt_succ hi)
      have hf : (run fetch (y,i)).OK (M,F.pos j.succ) 35 cap := by
        refine ⟨?_,?_,?_,?_⟩ <;> simp [fetch,fst,snd,get,op,lit,y,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,hr]
        dsimp [width] at hi
        omega
      rw [Tape.look_of_lt _ _ hi]
      exact (seq hf (readOne_ok ha v A o order s dualChart r j)).mono (by omega) le_rfl
    have ht := tabulate count (fetch.comp (readOne dualChart r)) y (width L a) 10 _ cap _ (by dsimp [width]; omega) hn hrow
    have e : Tape.tab (width L a) (fun i => D.look i (Tape.empty ℕ))=D := by
      apply Tape.ext_look (by rfl) (Tape.empty _); intro i hi; change i<width L a at hi; rw [Tape.look_tab,if_pos hi]
    rw [e] at ht
    exact ht.mono (by ring_nf; omega) le_rfl
  exact (seq hready (pair (hb false) (hb true))).mono (by unfold Work; dsimp only [width]; ring_nf; omega) le_rfl

end
end AdaptiveDFT.LinearAuxiliaryNativeRAM


