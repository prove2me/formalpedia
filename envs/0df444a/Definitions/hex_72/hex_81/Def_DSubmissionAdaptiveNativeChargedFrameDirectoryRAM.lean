-- Prove2me | Definitions.hex_72.hex_81.Def_DSubmissionAdaptiveNativeChargedFrameDirectoryRAM
-- name    : DSubmissionAdaptiveNativeChargedFrameDirectoryRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:47:07.409968+00:00
-- url     : https://prove2.me/theorems/72817c1d-c9c5-5de5-91dc-b3c774d81c64
-- title:
--   D module Submission.AdaptiveNative.ChargedFrameDirectoryRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_72.hex_e2.Def_DSubmissionAdaptiveNativeChargedFrameBanksRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # All charged count-bit queries from numeric geometry and label words

The program prepares the full-frame cores once, computes the mixed-radix
geometry for each count-bit position, and writes either the source descriptors
or the destination readout maps for every query. -/
namespace AdaptiveDFT.ChargedFrameDirectoryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveLabelFrames AdaptiveProductChart
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open ChargedFrameBanksRAM (Words Cores words cores geometry)
open ChargedFrameSpectatorsRAM (Shape Dims Gauge)
noncomputable section

abbrev Parameters := p (p w w) (p w w)
abbrev Input := p Parameters Words
abbrev Ready := p Parameters Cores
abbrev At := p Parameters w
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (k : ℕ) : Prog false s w := .atom (.lit k)
def exp2 {s : Ty} (e : Prog false s w) : Prog false s w := ((lit 2).fork e).comp LinearCoverInitialRAM.power
def product : Prog false Parameters w := op .mul (fst (.atom .fst)) (snd (.atom .fst))
def dim : Prog false Parameters w := op .add product (lit 2)
def arity : Prog false Parameters w := op .add (op .add product (lit 1)) (fst (.atom .snd))
def lo : Prog false At w := .atom .snd
def hi : Prog false At w := op .sub (op .sub (fst (snd (.atom .fst))) (lit 1)) lo
def dimensions : Prog false At Dims :=
  ((exp2 lo).fork (exp2 hi)).fork ((exp2 ((.atom .fst : Prog false At Parameters).comp dim)).fork
    (exp2 ((.atom .fst : Prog false At Parameters).comp arity)))
def base (L a m : ℕ) := 2^(L*a+1+m)
def volume (L a m : ℕ) := base L a m*base L a m

theorem span {L a m j : ℕ} (hj : j < m) : (geometry L a j (m-1-j)).B=base L a m := by
  have e : j+(1+(m-1-j+(L*a+1)))=L*a+1+m := by omega
  unfold base
  rw [←e]
  simp [geometry,Shape.B,Shape.J,Shape.K,Shape.T,pow_add]

theorem exp_ok {t : Ty} {q : Prog false t w} {x : t.T} {n k cap : ℕ} (hq : (run q x).OK n k cap)
    (h2 : 2≤cap) (hn : n≤cap) (hpow : 2^n≤cap) : (run (exp2 q) x).OK (2^n) (20*(n+1)+k+4) cap := by
  have hp := pair (s:=t) (x:=x) (f:=lit 2) (Bill.word_ok h2) hq
  exact (seq hp (LinearCoverInitialRAM.power_ok 2 n cap (by decide) hn hpow)).mono (by omega) le_rfl

theorem dimensions_ok (L a m f j cap : ℕ) (hj : j < m) (hc : base L a m+L*a+m+10≤cap) :
    (run dimensions (((L,a),m,f),j)).OK (geometry L a j (m-1-j)).words (140*(L*a+m+4)) cap := by
  let P : Parameters.T := ((L,a),m,f)
  let x : At.T := (P,j)
  let d := L*a+2
  let b := L*a+1+m
  have hn : j≤b ∧ m-1-j≤b ∧ d≤b := by dsimp [d,b]; omega
  have hpow (t : ℕ) (ht : t≤b) : 2^t≤cap := (Nat.pow_le_pow_right (by decide : 0<2) ht).trans (by change base L a m≤cap; omega)
  have h0 : (run lo x).OK j 1 cap := Bill.one_ok _ _
  have h1 : (run hi x).OK (m-1-j) 20 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [hi,lo,lit,op,fst,snd,x,P,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have hd : (run ((.atom .fst : Prog false At Parameters).comp dim) x).OK d 25 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dim,product,lit,op,fst,snd,x,P,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have hb : (run ((.atom .fst : Prog false At Parameters).comp arity) x).OK b 32 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [arity,product,lit,op,fst,snd,x,P,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have hH : (geometry L a j (m-1-j)).H=2^d := by dsimp [geometry,Shape.H,Shape.T,d]; rw [pow_succ (n:=L*a+1),mul_comm]
  have hres := pair (pair (exp_ok h0 (by omega) (by omega) (hpow _ hn.1)) (exp_ok h1 (by omega) (by omega) (hpow _ hn.2.1)))
    (pair (exp_ok hd (by omega) (by dsimp [d]; omega) (hpow _ hn.2.2)) (exp_ok hb (by omega) (by dsimp [b]; omega) (hpow _ le_rfl)))
  unfold Shape.words
  rw [hH,span hj]
  exact hres.mono (by dsimp [b,d]; omega) le_rfl

def initArgs : Prog false Input ChargedFrameBanksRAM.CoreInput :=
  ((snd (fst (.atom .fst))).fork (exp2 ((.atom .fst : Prog false Input Parameters).comp dim))).fork (.atom .snd)
def startCores : Prog false Input Ready := (Code.atom .fst).fork (initArgs.comp ChargedFrameBanksRAM.prepare)
def queryArgs : Prog false (p Ready w) ChargedFrameBanksRAM.Query :=
  let p' := fst (.atom .fst)
  let t := (p'.fork (.atom .snd)).comp dimensions
  (t.fork (snd (snd p'))).fork (snd (.atom .fst))
abbrev Group : Bool → Ty
  | false => Ty.a ChargedRectangleSourceRAM.Descriptor
  | true => Ty.a Gauge
def child : (dst : Bool) → Prog false ChargedFrameBanksRAM.Query (Group dst)
  | false => ChargedFrameBanksRAM.source
  | true => ChargedFrameBanksRAM.destination
def payload {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (lo hi f : ℕ) :
    (dst : Bool) → (Group dst).T
  | false => ChargedFrameBanksRAM.sourceEntries ha v number lo hi f
  | true => ChargedFrameBanksRAM.destinationEntries ha v lo hi f
def count : Prog false Ready w := fst (snd (.atom .fst))
def compile (dst : Bool) : Prog false Input (Ty.a (Group dst)) :=
  startCores.comp (.tab count (queryArgs.comp (child dst)))
def directory {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (m f : ℕ) (dst : Bool) :
    Tape (Group dst).T := ⟨m,fun j => payload ha v number j.val (m-1-j.val) f dst⟩
def physical {L a n : ℕ} (v : Fin n → Anchors L a) (number : Fin n → ℕ) (m f : ℕ) : Input.T :=
  (((L,a),m,f),words v number)
def PerQuery (L a n m f : ℕ) :=
  let V := volume L a m
  (n+1)*(900*(V+1)+650*(V^f+1)+108)+140*(L*a+m+4)+45
def Work (L a n m f : ℕ) :=
  (n+1)*(ChargedFrameBanksRAM.CoreWork L a+8)+(m+1)*(PerQuery L a n m f+8)+24*(L*a+4)+80
def Cap (L a n m f : ℕ) :=
  ChargedFrameBanksRAM.CoreCap L a n+volume L a m+(volume L a m)^f+base L a m+2^(L*a+2)+L*a+n+m+30

theorem child_ok {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (lo hi f : ℕ) (dst : Bool) :
    let s := geometry L a lo hi
    (run (child dst) ((s.words,f),cores ha v number)).OK (payload ha v number lo hi f dst)
      ((n+1)*(ChargedFrameBanksRAM.QueryWork s f+8)) (ChargedFrameBanksRAM.QueryCap s n f) := by
  cases dst
  · exact ChargedFrameBanksRAM.source_ok ha v number lo hi f
  · exact ChargedFrameBanksRAM.destination_ok ha v number lo hi f

theorem compile_ok {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (m f : ℕ) (dst : Bool) :
    (run (compile dst) (physical v number m f)).OK (directory ha v number m f dst) (Work L a n m f) (Cap L a n m f) := by
  let cap := Cap L a n m f
  let P : Parameters.T := ((L,a),m,f)
  let x : Input.T := (P,words v number)
  let y : Ready.T := (P,cores ha v number)
  let D := directory ha v number m f dst
  have hp := Nat.two_pow_pos (L*a+2)
  have hmeta : base L a m+L*a+m+10≤cap := by dsimp [cap,Cap]; omega
  have hH : 2^(L*a+2)≤cap := by dsimp [cap,Cap]; omega
  have hd : (run ((.atom .fst : Prog false Input Parameters).comp dim) x).OK (L*a+2) 25 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dim,product,lit,op,fst,snd,x,P,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have H := exp_ok hd (by omega) (by omega) hH
  have ha' : (run (snd (fst (.atom .fst)) : Prog false Input w) x).OK a 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have args := pair (pair ha' H) (g:=.atom .snd) (Bill.one_ok (words v number) cap)
  have hcore := (ChargedFrameBanksRAM.prepare_ok ha v number).mono le_rfl
    (show ChargedFrameBanksRAM.CoreCap L a n≤cap by dsimp [cap,Cap]; omega)
  have hrdy := pair (s:=Input) (x:=x) (f:=.atom .fst) (Bill.one_ok P cap) (seq args hcore)
  have hcount : (run count y).OK m 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [count,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hrow (j : ℕ) (hj : j < m) : (run (queryArgs.comp (child dst)) (y,j)).OK (D.look j (Group dst).blank) (PerQuery L a n m f) cap := by
    let s := geometry L a j (m-1-j)
    have hgeom := dimensions_ok L a m f j cap hj hmeta
    have harg : (run ((fst (.atom .fst)).fork (.atom .snd) : Prog false (p Ready w) At) (y,j)).OK (P,j) 7 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hf : (run (snd (snd (fst (.atom .fst))) : Prog false (p Ready w) w) (y,j)).OK f 8 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hs : (run (snd (.atom .fst) : Prog false (p Ready w) Cores) (y,j)).OK (cores ha v number) 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hq := pair (pair (seq harg hgeom) hf) hs
    have hchild := child_ok ha v number j (m-1-j) f dst
    have hV : s.V=volume L a m := congrArg₂ Nat.mul (span hj) (span hj)
    change (run (child dst) ((s.words,f),cores ha v number)).OK _ ((n+1)*(ChargedFrameBanksRAM.QueryWork s f+8)) (ChargedFrameBanksRAM.QueryCap s n f) at hchild
    unfold ChargedFrameBanksRAM.QueryWork ChargedFrameBanksRAM.QueryCap at hchild
    rw [hV] at hchild
    rw [Tape.look_of_lt D (Group dst).blank hj]
    exact (seq hq (hchild.mono le_rfl (show _≤cap by dsimp [cap,Cap]; omega))).mono (by dsimp only [PerQuery]; ring_nf; omega) le_rfl
  have ht := tabulate count (queryArgs.comp (child dst)) y m 5 _ cap _ (by omega) hcount hrow
  have htape : Tape.tab m (fun j => D.look j (Group dst).blank)=D := by
    apply Tape.ext_look (by rfl) (Group dst).blank; intro j hj; change j < m at hj; rw [Tape.look_tab,if_pos hj]
  rw [htape] at ht
  exact (seq hrdy ht).mono (by unfold Work; ring_nf; omega) le_rfl

/-- This tape has exactly the layout expected directly by the charged
destination executor, including its query-major and endpoint-major nesting. -/
theorem readout_at {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (m f : ℕ) (j : Fin m) (l : Fin n) :
    ChargedRectangleReadoutRAM.chart (directory ha v number m f true) j l =
      ChargedFrameChartRAM.chart ha (v l) j (m-1-j.val) f true := by
  let G : ChargedRectangleReadoutRAM.MapBank := directory ha v number m f true
  let T := ChargedFrameBanksRAM.destinationEntries ha v j (m-1-j.val) f
  have h : G.look j (Tape.empty _)=T := Tape.look_of_lt G (Tape.empty _) j.isLt
  change (G.look j (Tape.empty _)).look l (Tape.empty _)=_
  rw [h]
  exact Tape.look_of_lt T _ l.isLt

/-- Each source query contains the actual label ID and the inverse chart used
by the charged source gather. -/
theorem source_at {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (m f : ℕ) (j : Fin m) (l : Fin n) :
    ((directory ha v number m f false).look j (Tape.empty _)).look l ChargedRectangleSourceRAM.Descriptor.blank =
      (number l,ChargedFrameChartRAM.chart ha (v l) j (m-1-j.val) f false) := by
  let G : Tape ChargedRectangleSourceRAM.Descriptors := directory ha v number m f false
  let T := ChargedFrameBanksRAM.sourceEntries ha v number j (m-1-j.val) f
  have h : G.look j (Tape.empty _)=T := Tape.look_of_lt G (Tape.empty _) j.isLt
  change (G.look j (Tape.empty _)).look l ChargedRectangleSourceRAM.Descriptor.blank=_
  rw [h]
  exact Tape.look_of_lt T _ l.isLt

end
end AdaptiveDFT.ChargedFrameDirectoryRAM


