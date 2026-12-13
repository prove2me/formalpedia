-- Prove2me | Definitions.hex_1e.hex_ea.Def_DSubmissionAdaptiveNativeLinearFreeChartTagsRAM
-- name    : DSubmissionAdaptiveNativeLinearFreeChartTagsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:11:49.165236+00:00
-- url     : https://prove2.me/theorems/1eeaf5a6-2eb7-5708-9111-6dd3c082b940
-- title:
--   D module Submission.AdaptiveNative.LinearFreeChartTagsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e9.hex_56.Def_DSubmissionAdaptiveNativeLinearFreeProjectionRAM
import Definitions.hex_a7.hex_30.Def_DSubmissionAdaptiveNativeLinearAuxiliaryChartCompilerRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Number the canonical product-chart stars and primal/dual slots

Scan coordinate/letter pairs in lexicographic order. Front stars are present
non-anchor letters. Back stars are absent non-omitted letters. The resulting
star tape contains the front stars followed by the back stars, so the special
second vector can be inserted at the front length by a constant-time index. -/

namespace AdaptiveDFT.LinearFreeChartTagsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearFreeProjectionRAM (Row Bits)
noncomputable section

abbrev Tag := p w w
abbrev Tags := Ty.a Tag
abbrev Source := p w (Ty.a Row)
abbrev ScanStep := p Source (p w Tags)
abbrev Append := p Tags Tag
abbrev Two := p Tags Tags
abbrev Output := p Tags (p Bits (p Bits w))
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s u : Ty} (f : Prog false s (Ty.a u)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def inc {s : Ty} (p : Prog false s w) := op .add p (lit 1)

def tape (A : List Tag.T) : Tape Tag.T := Tape.tab A.length (fun i => A[i]?.getD (0,0))
def datum (q k : ℕ) : Tag.T := (k/q,k%q)
def keep (front : Bool) (q : ℕ) (R : Tape Row.T) (k : ℕ) : Bool :=
  let p := datum q k
  let r := R.look p.1 Row.blank
  if front then decide (r.2.look p.2 0≠0 ∧ p.2≠r.1.1) else decide (r.2.look p.2 0=0 ∧ p.2≠r.1.2)

def list (front : Bool) (q : ℕ) (R : Tape Row.T) (n : ℕ) :=
  ((List.range n).filter (keep front q R)).map (datum q)
def stars (q : ℕ) (R : Tape Row.T) := list true q R (R.len*q) ++ list false q R (R.len*q)
def frontCount (q : ℕ) (R : Tape Row.T) := (list true q R (R.len*q)).length+1
def slot (h d : ℕ) (dual : Bool) (i : ℕ) :=
  let j := if dual then (i+h)%d else i
  if j=0 then 0 else if j=h then 1 else if j<h then j+1 else j

def result (q : ℕ) (R : Tape Row.T) : Output.T :=
  let T := stars q R
  let h := frontCount q R
  let d := T.length+2
  (tape T,Tape.tab d (slot h d false),Tape.tab d (slot h d true),h)

def size : Prog false Source w := op .mul (len (.atom .snd)) (.atom .fst)
def point : Prog false ScanStep Tag :=
  (op .div (fst (.atom .snd)) (fst (.atom .fst))).fork (op .mod (fst (.atom .snd)) (fst (.atom .fst)))
def inspect : Prog false (p Source Tag) (p Tag Row) :=
  (Code.atom .snd).fork (get (snd (.atom .fst)) (fst (.atom .snd)))
def decision (front : Bool) : Prog false (p Tag Row) w :=
  let j := snd (.atom .fst)
  let r := if front then fst (fst (.atom .snd)) else snd (fst (.atom .snd))
  let different := op .add (op .sub j r) (op .sub r j)
  let b := get (snd (.atom .snd)) j
  if front then .ifz b (lit 0) different else .ifz b different (lit 0)
def push : Prog false Append Tags :=
  .tab (inc (len (.atom .fst))) (.ifz (op .lt (.atom .snd) (len (fst (.atom .fst))))
    (snd (.atom .fst)) (get (fst (.atom .fst)) (.atom .snd)))
def step (front : Bool) : Prog false ScanStep Tags :=
  .ifz (((Code.atom .fst).fork point).comp (inspect.comp (decision front))) (snd (.atom .snd))
    (((snd (.atom .snd)).fork point).comp push)
def scan (front : Bool) : Prog false Source Tags := .loop size (.tab (lit 0) ((lit 0).fork (lit 0))) (step front)

theorem push_ok (A : List Tag.T) (t : Tag.T) (c : ℕ) (hc : A.length+1≤c) :
    (run push (tape A,t)).OK (tape (A++[t])) (40*(A.length+2)) c := by
  let x : Append.T := (tape A,t)
  have hn : (run (inc (len (.atom .fst)) : Prog false Append w) x).OK (A.length+1) 12 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [inc,op,len,lit,x,tape,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  let cell : Prog false (p Append w) Tag := .ifz (op .lt (.atom .snd) (len (fst (.atom .fst))))
    (snd (.atom .fst)) (get (fst (.atom .fst)) (.atom .snd))
  have hr (i : ℕ) (hi : i<A.length+1) : (run cell (x,i)).OK ((A++[t])[i]?.getD (0,0)) 28 c := by
    by_cases h : i<A.length
    · refine ⟨?_,?_,?_,?_⟩ <;> simp [cell,x,tape,op,len,fst,snd,get,Code.run,Atom.run,NOp.run,
        Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank,Tape.look_tab,h,List.getElem?_append]; omega
    · have hx : i=A.length := by omega
      subst i
      refine ⟨?_,?_,?_,?_⟩ <;> simp [cell,x,tape,op,len,fst,snd,get,Code.run,Atom.run,NOp.run,
        Bill.pay,Bill.pass,Bill.one,Bill.word]; omega
  change (run (.tab _ cell) x).OK (Tape.tab (A++[t]).length _) _ _
  simp only [List.length_append,List.length_singleton]
  exact (tabulate _ cell x (A.length+1) 12 28 c _ hc hn hr).mono (by omega : 12+(28+4)*(A.length+1)+4≤40*(A.length+2)) le_rfl

theorem list_length (front : Bool) (q : ℕ) (R : Tape Row.T) (n : ℕ) :
    (list front q R n).length≤n := by
  simpa [list] using List.length_filter_le (keep front q R) (List.range n)

def work (q : ℕ) (R : Tape Row.T) := 1200*(R.len*q+2)^2
def cap (q : ℕ) (R : Tape Row.T) := 5*(R.len*q+1)+R.len+q+10
def bounded (q : ℕ) (R : Tape Row.T) :=
  ∀ i<R.len, (R.look i Row.blank).1.1≤q ∧ (R.look i Row.blank).1.2≤q

theorem bounds (n l q c : ℕ) (h : n+l+q+5≤c) : n≤c ∧ l≤c ∧ q≤c := by omega
theorem distBound (u v c : ℕ) (ha : u≤c) (hb : v≤c) : u-v≤c ∧ v-u≤c ∧ u-v+(v-u)≤c := by omega
theorem apart (u v : ℕ) : u-v+(v-u)≠0 ↔ u≠v := by omega
theorem score_iff (front : Bool) (z j a o : ℕ) :
    let p := if front then a else o
    (if (if front then z≠0 else z=0) then j-p+(p-j) else 0)≠0 ↔
      (if front then decide (z≠0 ∧ j≠a) else decide (z=0 ∧ j≠o))=true := by
  cases front with
  | false =>
    change (if z=0 then j-o+(o-j) else 0)≠0 ↔ decide (z=0 ∧ j≠o)=true
    rw [decide_eq_true_eq]
    by_cases hz : z=0
    · rw [if_pos hz,apart]; simp [hz]
    · rw [if_neg hz]; simp [hz]
  | true =>
    change (if z≠0 then j-a+(a-j) else 0)≠0 ↔ decide (z≠0 ∧ j≠a)=true
    rw [decide_eq_true_eq]
    by_cases hz : z≠0
    · rw [if_pos hz,apart]; simp [hz]
    · rw [if_neg hz]; simp [hz]
theorem branch {s t : Ty} {f : Prog false s w} {g h : Prog false s t} {x : s.T} {n a b cap : ℕ} {z : t.T}
    (hf : (run f x).OK n a cap) (hg : (if n=0 then run g x else run h x).OK z b cap) :
    (run (.ifz f g h) x).OK z (a+b+1) cap :=
  (hf.pass (f:=fun m => if m=0 then run g x else run h x) hg).pay (Nat.zero_le cap)

theorem scan_ok (front : Bool) (q : ℕ) (R : Tape Row.T) (hq : 0<q) (hR : bounded q R) :
    (run (scan front) (q,R)).OK (tape (list front q R (R.len*q))) (350*(R.len*q+2)^2) (cap q R) := by
  let x : Source.T := (q,R)
  let N := R.len*q
  let C := cap q R
  have hc : N+R.len+q+5≤C := by dsimp [C,cap,N]; omega
  obtain ⟨hNc,hRc,hqc⟩ := bounds _ _ _ _ hc
  have hsz : (run size x).OK N 10 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [size,op,len,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; exact ⟨hRc,hNc⟩
  have hzero : (run (.tab (lit 0) ((lit 0).fork (lit 0)) : Prog false Source Tags) x).OK
      (tape (list front q R 0)) 5 C := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [lit,Code.run,Atom.run,Bill.tab,Bill.sow,Bill.steps,Bill.one,Bill.word,Bill.pass,Bill.pay,list,tape]
    rfl
  have HR (i : ℕ) (hi : i<N) : (run (step front) (x,i,tape (list front q R i))).OK
      (tape (list front q R (i+1))) (40*(N+2)+220) C := by
    let A := list front q R i
    let cur : ScanStep.T := (x,i,tape A)
    let d := datum q i
    let r := R.look d.1 Row.blank
    have hcoord : d.1<R.len := (Nat.div_lt_iff_lt_mul hq).2 hi
    have hletter : d.2<q := Nat.mod_lt _ hq
    obtain ⟨ha,ho⟩ := hR d.1 hcoord
    change r.1.1≤q at ha
    change r.1.2≤q at ho
    have aa : r.1.1≤C := ha.trans hqc
    have oo : r.1.2≤C := ho.trans hqc
    have dd : d.2≤C := hletter.le.trans hqc
    have hl := list_length front q R i
    have hpt : (run point cur).OK d 22 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [point,fst,op,cur,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]
      change i/q≤C ∧ i%q≤C
      exact ⟨hcoord.le.trans hRc,hletter.le.trans hqc⟩
    have hctx := pair (f:=(.atom .fst : Prog false ScanStep Source)) (x:=cur) (Bill.one_ok x C) hpt
    have hpre : (run inspect (x,d)).OK (d,r) 15 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [inspect,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    let v := r.2.look d.2 0
    let anchor := if front then r.1.1 else r.1.2
    let score := if (if front then v≠0 else v=0) then d.2-anchor+(anchor-d.2) else 0
    obtain ⟨d₁,d₂,d₃⟩ := distBound _ _ _ dd aa
    obtain ⟨r₁,r₂,r₃⟩ := distBound _ _ _ dd oo
    have he : (run (decision front) (d,r)).OK score 60 C := by
      cases front <;> by_cases hv : v=0 <;>
        refine ⟨?_,?_,?_,?_⟩ <;> simp [decision,op,lit,fst,snd,get,score,anchor,v,Code.run,Atom.run,
          NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank] at hv ⊢ <;> simp [hv] <;> omega
    have htest := seq hctx (seq hpre he)
    have ht : score≠0 ↔ keep front q R i := by
      exact score_iff front v d.2 r.1.1 r.1.2
    have hlist : list front q R (i+1)=if keep front q R i then A++[d] else A := by
      simp [list,List.range_succ,List.filter_append,A,d]
      split <;> simp_all
    rw [hlist]
    by_cases hkeep : keep front q R i
    · rw [if_pos hkeep]
      have hprior : (run (snd (.atom .snd) : Prog false ScanStep Tags) cur).OK (tape A) 3 C := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      have hh := seq (pair hprior hpt) (push_ok A d C (by dsimp [A]; omega))
      have hbranch : (if score=0 then run (snd (.atom .snd)) cur else run (((snd (.atom .snd)).fork point).comp push) cur).OK
          (tape (A++[d])) (3+(22+1)+40*(A.length+2)+1) C := by simpa [ht.mpr hkeep] using hh
      exact (branch htest hbranch).mono (by dsimp [A]; omega) le_rfl
    · rw [if_neg hkeep]
      have hz : score=0 := by by_contra! h; exact hkeep (ht.mp h)
      have hprior : (run (snd (.atom .snd) : Prog false ScanStep Tags) cur).OK (tape A) 3 C := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      have hbranch : (if score=0 then run (snd (.atom .snd)) cur else run (((snd (.atom .snd)).fork point).comp push) cur).OK (tape A) 3 C := by simpa [hz] using hprior
      exact (branch htest hbranch).mono (by omega) le_rfl
  have ht := Bill.native_steps_ok (v:=fun i => tape (list front q R i)) (f:=fun i st => run (step front) (x,i,st))
    (fun _ => 40*(N+2)+220) N C (by omega) HR
  let iter (n : ℕ) := (run (.tab (lit 0) ((lit 0).fork (lit 0)) : Prog false Source Tags) x).pass (fun z => Bill.steps z (fun i t => run (step front) (x,i,t)) n)
  exact ((hsz.pass (f:=iter) (hzero.pass ht)).pay (t:=1) (Nat.zero_le C)).mono (by simp [N]; ring_nf; omega) le_rfl

def nf : Prog false Two w := len (.atom .fst)
def nb : Prog false Two w := len (.atom .snd)
def length : Prog false Two w := op .add nf nb
def cut : Prog false Two w := inc nf
def dim : Prog false Two w := op .add length (lit 2)
def mergeCell : Prog false (p Two w) Tag :=
  let left := fst (.atom .fst)
  let t := len left
  .ifz (op .lt (.atom .snd) t) (get (snd (.atom .fst)) (op .sub (.atom .snd) t)) (get left (.atom .snd))
def merge : Prog false Two Tags := .tab length mergeCell
def orderIndex (dual : Bool) : Prog false (p Two w) w :=
  if dual then op .mod (op .add (.atom .snd) ((Code.atom .fst).comp cut)) ((Code.atom .fst).comp dim) else .atom .snd
def slotCode : Prog false (p w w) w :=
  let i := (Code.atom .snd : Prog false (p w w) w)
  let h := (Code.atom .fst : Prog false (p w w) w)
  .ifz i (lit 0) (.ifz (op .lt i h) (.ifz (op .lt h i) (lit 1) i) (inc i))
def slotCell (dual : Bool) : Prog false (p Two w) w :=
  (((Code.atom .fst).comp cut).fork (orderIndex dual)).comp slotCode
def slots (dual : Bool) : Prog false Two Bits := .tab dim (slotCell dual)
def finish : Prog false Two Output :=
  merge.fork ((slots false).fork ((slots true).fork cut))

/-- Build all ordinary stars in their Python order and the primal and
rotated dual slot tapes. The last word is the primal prefix dimension. -/
def compile : Prog false Source Output := ((scan true).fork (scan false)).comp finish

theorem finish_ok (A B : List Tag.T) (c : ℕ) (hc : 2*(A.length+B.length+2)+3≤c) :
    let n := A.length+B.length+2
    let h := A.length+1
    (run finish (tape A,tape B)).OK (tape (A++B),Tape.tab n (slot h n false),Tape.tab n (slot h n true),h)
      (350*(n+1)) c := by
  intro n h
  let x : Two.T := (tape A,tape B)
  have hlen : (run length x).OK (A.length+B.length) 15 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [length,nf,nb,op,len,x,tape,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hd : (run dim x).OK n 20 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dim,length,nf,nb,op,lit,len,x,tape,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hcut : (run cut x).OK h 12 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [cut,nf,inc,op,lit,len,x,tape,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hmerge : (run merge x).OK (tape (A++B)) (50*(n+1)) c := by
    have hr (i : ℕ) (hi : i<A.length+B.length) : (run mergeCell (x,i)).OK ((A++B)[i]?.getD (0,0)) 40 c := by
      by_cases h : i<A.length
      · refine ⟨?_,?_,?_,?_⟩ <;> simp [mergeCell,len,get,op,fst,snd,x,tape,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,
          Ty.blank,List.getElem?_append,h,Tape.look_tab]; omega
      · have hl : i-A.length<B.length := by omega
        refine ⟨?_,?_,?_,?_⟩ <;> simp [mergeCell,len,get,op,fst,snd,x,tape,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,
          Ty.blank,List.getElem?_append,h,hl,Tape.look_tab]; omega
    change (run (.tab length mergeCell) x).OK (Tape.tab (A++B).length _) _ _
    rw [List.length_append]
    exact (tabulate _ _ x _ _ _ c _ (by omega) hlen hr).mono (by dsimp [n]; omega) le_rfl
  have hslots (d : Bool) : (run (slots d) x).OK (Tape.tab n (slot h n d)) (135*(n+1)) c := by
    have hr (i : ℕ) (hi : i<n) : (run (slotCell d) (x,i)).OK (slot h n d i) 125 c := by
      let j := if d then (i+h)%n else i
      have hbound : j<n := by dsimp [j]; split <;> first | exact Nat.mod_lt _ (by dsimp [n]; omega) | exact hi
      have hmod := Nat.mod_lt (i+(A.length+1)) (by omega : 0<A.length+B.length+2)
      have he : (run (orderIndex d) (x,i)).OK j 60 c := by
        cases d <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [orderIndex,cut,dim,length,nf,nb,op,len,lit,inc,x,tape,
          Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; dsimp [n,h] at hi hbound ⊢; omega
      have hcut' := seq (f:=(.atom .fst : Prog false (p Two w) Two)) (x:=(x,i)) (Bill.one_ok x c) hcut
      have hcj : (run slotCode (h,j)).OK (slot h n d i) 30 c := by
        change (run slotCode (h,j)).OK (if j=0 then 0 else if j=h then 1 else if j<h then j+1 else j) _ _
        by_cases hz : j=0 <;> by_cases h1 : j<h <;> by_cases h2 : h<j <;>
          refine ⟨?_,?_,?_,?_⟩ <;> simp [slotCode,inc,lit,op,Code.run,Atom.run,NOp.run,Bill.one,
            Bill.word,Bill.pay,Bill.pass,hz,h1,h2] <;> dsimp [n,h] at * <;> omega
      exact (seq (pair hcut' he) hcj).mono (by omega) le_rfl
    exact (tabulate _ _ x n 20 125 c _ (by dsimp [n]; omega) hd hr).mono (by omega) le_rfl
  exact (pair hmerge (pair (hslots false) (pair (hslots true) hcut))).mono (by dsimp [n]; omega) le_rfl

theorem compile_ok (q : ℕ) (R : Tape Row.T) (hq : 0<q) (hR : bounded q R) :
    (run compile (q,R)).OK (result q R) (work q R) (cap q R) := by
  let n := R.len*q
  let A := list true q R n
  let B := list false q R n
  have ha := list_length true q R n
  have hb := list_length false q R n
  have hcap : 2*(A.length+B.length+2)+3≤cap q R := by dsimp [cap,A,B,n] at *; omega
  have h := seq (pair (scan_ok true q R hq hR) (scan_ok false q R hq hR)) (finish_ok A B _ hcap)
  simp only [result,stars,List.length_append,frontCount]
  exact h.mono (by change 350*(n+2)^2+(350*(n+2)^2+1)+350*(A.length+B.length+2+1)+1≤1200*(n+2)^2; change A.length≤n at ha; change B.length≤n at hb; nlinarith) le_rfl

theorem projection_bounded (L q : ℕ) (T : LinearFreeProjectionRAM.Words.T) :
    bounded q (LinearFreeProjectionRAM.result L q T) := by
  intro i hi
  change i<L at hi
  rw [LinearFreeProjectionRAM.result,Tape.look_tab,if_pos hi]
  let v := LinearFreeProjectionRAM.flags q T i
  have hv : v.len=q := Tape.len_sow ..
  have le (p : Bool) (n : ℕ) (hn : n≤q) : LinearFreeProjectionRAM.first p v n≤q := by
    induction n with
    | zero => exact hv.le
    | succ n ih =>
      rw [LinearFreeProjectionRAM.first]
      split
      · exact ih (by omega)
      · by_cases he : v.look n 0=(if p then 1 else 0) <;> simp [he,hv]; omega
  exact ⟨le true q le_rfl,le false q le_rfl⟩

end
end AdaptiveDFT.LinearFreeChartTagsRAM


