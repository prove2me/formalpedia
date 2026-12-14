-- Prove2me | Definitions.hex_cc.hex_fc.Def_DSubmissionMultiscaleGenericSchedulerRAM
-- name    : DSubmissionMultiscaleGenericSchedulerRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:35:15.258951+00:00
-- url     : https://prove2.me/theorems/ccfc8017-352a-5bb6-8f66-938306041840
-- title:
--   D module Submission.Multiscale.GenericSchedulerRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_72.hex_2e.Def_DSubmissionMultiscaleGenericBatchRAM
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_1b.hex_d8.Def_DSubmissionAdaptiveNativeMiddleBankPackingRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Scheduling every middle batch of an arbitrary boundary program

Generic-plan copy of AdaptiveNative/FlatMiddleSchedulerRAM.lean from the leader's proof tree (credit: original authors); only the boundary program is abstracted.

The plan-independent pieces (`dims`, `capacity`, `chunks`, `grid`, `split`,
`output`, `write_at`, `peak`, `RowWalsh`, `output_low`, `join_layers`,
`chunks_le_two`, `peak_linear`) are reused from the original. Only the
programs and theorems that mention the traversal plan are copied, together
with the private scatter helpers they need.
-/

namespace Multiscale.GenericSchedulerRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort Signal)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data)
open AdaptiveDFT.MiddleBankPackingRAM (Write params count)
open AdaptiveDFT.FlatMiddleSchedulerRAM (Dims dims Grid Join Parts capacity chunks grid split output
  slot_split write_at peak RowWalsh output_low join_layers)
open Multiscale.GenericBatchRAM (Traversal)
noncomputable section

abbrev Program := Code false ChildPort
abbrev Input (plan : Ty) := p Dims (p (Traversal plan) Signal)
def packet {plan : Ty} (W B V S : ℕ) (Q : (Traversal plan).T) (X : Tape ℂ) : (Input plan).T :=
  (dims W B V S,Q,X)

def fst {s u v : Ty} (g : Program s (p u v)) := g.comp (.atom .fst)
def snd {s u v : Ty} (g : Program s (p u v)) := g.comp (.atom .snd)
def len {s u : Ty} (g : Program s (a u)) := g.comp (.atom .len)
def op {s : Ty} (o : NOp) (x y : Program s w) := (x.fork y).comp (.atom (.int o))
def get {s t : Ty} (g : Program s (a t)) (i : Program s w) := (g.fork i).comp (.atom .look)
def wOf : Program Dims w := fst (.atom .fst)
def bOf : Program Dims w := snd (.atom .fst)
def vOf : Program Dims w := fst (.atom .snd)
def sOf : Program Dims w := snd (.atom .snd)
def capacityCode : Program Dims w := op .mul (op .mul wOf sOf) vOf
def chunksCode : Program Dims w := op .add (op .div (op .sub sOf (.atom (.lit 1))) bOf) (.atom (.lit 1))
def length {plan : Ty} : Program (Input plan) w := len (snd (.atom .snd))
def blocks {plan : Ty} : Program (Input plan) w :=
  op .div length (.comp (.atom .fst) capacityCode)
def batchArgs {plan : Ty} : Program (p (p (Input plan) w) w) (GenericBatchRAM.Input plan) :=
  let original := fst (.atom .fst)
  let cfg := fst original
  let start := op .mul (snd (.atom .fst)) (cfg.comp capacityCode)
  let pos := op .mul (.atom .snd) (cfg.comp bOf)
  .fork (.fork (.fork cfg (.fork start pos)) (fst (snd original))) (snd (snd original))
def group {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (p (Input plan) w) (a (a Write)) :=
  .tab (.comp (fst (.atom .fst)) chunksCode) (batchArgs.comp (GenericBatchRAM.execute exec))
def batches {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (Input plan) Grid := .tab blocks (group exec)
def prepare {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (Input plan) Join := .fork (.fork (.atom .fst) length) (batches exec)

def parts : Program (p Join w) Parts :=
  let cfg := fst (fst (.atom .fst))
  let i := .atom .snd
  let row := op .div i (cfg.comp vOf)
  let label := op .div row (cfg.comp sOf)
  .fork (.fork (op .div label (cfg.comp wOf)) (op .mod label (cfg.comp wOf)))
        (.fork (op .mod row (cfg.comp sOf)) (op .mod i (cfg.comp vOf)))

def fetch : Program (p Join Parts) Write :=
  let cfg := fst (fst (.atom .fst))
  let B := cfg.comp bOf
  let b := fst (fst (.atom .snd))
  let l := snd (fst (.atom .snd))
  let slot := fst (snd (.atom .snd))
  let x := snd (snd (.atom .snd))
  let j := op .div slot B
  let r := op .mod slot B
  let rem := op .sub (cfg.comp sOf) (op .mul j B)
  let live := Code.ifz (op .lt B rem) rem B
  let index := op .add (op .mul (op .add (op .mul l live) r) (cfg.comp vOf)) x
  get (get (get (snd (.atom .fst)) b) j) index

def writeCell : Program (p Join w) Write := (Code.fork (.atom .fst) parts).comp fetch
def scatter : Program Join Signal := .sow (snd (.atom .fst)) (snd (.atom .fst)) writeCell
def execute {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (Input plan) Signal := (prepare exec).comp scatter

theorem seq {s t u : Ty} {f : Program s t} {g : Program t u} {h : Handler ChildPort}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Program s t} {g : Program s u} {h : Handler ChildPort}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))
theorem array {s t : Ty} {f : Program s w} {g : Program (p s w) t} {h : Handler ChildPort}
    {x : s.T} {ys : ℕ → t.T} {n k cap : ℕ} {W : ℕ → ℕ} (hn : n≤cap)
    (hf : (f.run h x).OK n k cap) (hg : ∀ i<n, (g.run h (x,i)).OK (ys i) (W i) cap) :
    ((f.tab g).run h x).OK (Tape.tab n ys) (k+3+4*n+∑ i ∈ range n,W i) cap := by
  have ht := Bill.tab_ok W n cap t.blank hn hg
  have hh := (hf.pass (f:=fun l => Bill.tab l t.blank (fun i => g.run h (x,i))) ht).pay (t:=1) (Nat.zero_le cap)
  exact hh.mono (by simp [sum_add_distrib]; omega) le_rfl

theorem flatLt {l w x n : ℕ} (hl : l<n) (hx : x<w) : l*w+x<n*w := by
  have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at h
  omega
theorem flatParts (w l x : ℕ) (hx : x<w) : (l*w+x)/w=l ∧ (l*w+x)%w=x := by
  have hw : 0<w := by omega
  rw [Nat.mul_comm l w,Nat.mul_add_div hw,Nat.div_eq_of_lt hx]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hx]

theorem parts_bounds {W V S K i : ℕ} (hW : 0<W) (hV : 0<V) (hS : 0<S)
    (hi : i<K*capacity W V S) :
    let d := split W V S i
    d.1.1<K ∧ d.1.2<W ∧ d.2.1<S ∧ d.2.2<V := by
  intro d
  have hk : i<K*W*S*V := by simpa [capacity,Nat.mul_assoc] using hi
  have h1 := (Nat.div_lt_iff_lt_mul hV).2 hk
  have h2 := (Nat.div_lt_iff_lt_mul hS).2 h1
  exact ⟨(Nat.div_lt_iff_lt_mul hW).2 h2,Nat.mod_lt _ hW,Nat.mod_lt _ hS,Nat.mod_lt _ hV⟩

/-- The inverse lookup used by the scatter selects an occupied pair and its stored
destination is exactly the current address. Thus the global writes cover every cell once. -/
theorem batches_ok {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) (h : Handler ChildPort) (W B V S K cap : ℕ) (Q : (Traversal plan).T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hV : 0<V) (hS : 0<S)
    (hN : X.len=K*capacity W V S) (hcap : peak W B V S X.len≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V S (b*capacity W V S) (j*B) X)).OK (Y b j) (work b j) cap) :
    ((batches exec).run h (packet W B V S Q X)).OK (grid W B V S K Y)
      (100*(K+1)+(∑ b ∈ range K, ∑ j ∈ range (chunks B S), (work b j+360*(W+1)*(B+1)*(V+1)+300*(W*B*V+1)+200))) cap := by
  let I := packet W B V S Q X
  let C := capacity W V S
  let J := chunks B S
  have hC : 0<C := Nat.mul_pos (Nat.mul_pos hW hS) hV
  have hK : X.len/C=K := by rw [hN,Nat.mul_div_cancel _ hC]
  have hKN := Nat.div_le_self X.len C
  rw [hK] at hKN
  have hc := hcap
  unfold peak at hc
  have hlen : (blocks.run h I).OK K 40 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [blocks,length,capacityCode,wOf,sOf,vOf,op,len,fst,snd,I,packet,dims,
      Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pass,Bill.pay] <;> change X.len/(W*S*V)=K at hK <;> unfold capacity at hc <;> omega
  have hgroup (b : ℕ) (hb : b<K) : ((group exec).run h (I,b)).OK
      (Tape.tab J fun j => MiddleBankPackingRAM.entries W B V S (b*C) (j*B) (Y b j))
      (56+(∑ j ∈ range J,(work b j+360*(W+1)*(B+1)*(V+1)+300*(W*B*V+1)+200))) cap := by
    have hblock := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul,←hN] at hblock
    have hsCap : S≤cap := by omega
    have hjCap : (S-1)/B+1≤cap := by change chunks B S ≤ cap; omega
    have hnum : ((Code.comp (fst (.atom .fst)) chunksCode : Program (p (Input plan) w) w).run h (I,b)).OK J 32 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [chunksCode,sOf,bOf,I,packet,dims,op,fst,snd,Code.run,Atom.run,NOp.run,
        Bill.word,Bill.one,Bill.pass,Bill.pay]
      omega
    have hbatch (j : ℕ) (hj : j<J) : ((batchArgs.comp (GenericBatchRAM.execute exec)).run h ((I,b),j)).OK
        (MiddleBankPackingRAM.entries W B V S (b*C) (j*B) (Y b j))
        (work b j+300*(W+1)*(B+1)*(V+1)+300*(W*B*V+1)+180) cap := by
      have hpos : j*B≤S := by
        have hj' : j≤(S-1)/B := by change j<(S-1)/B+1 at hj; omega
        exact (Nat.mul_le_mul_right B hj').trans ((Nat.div_mul_le_self ..).trans (Nat.sub_le ..))
      have args : (batchArgs.run h ((I,b),j)).OK ((params W B V S (b*C) (j*B),Q),X) 79 cap := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [batchArgs,capacityCode,wOf,sOf,vOf,bOf,op,fst,snd,I,packet,dims,
          Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pass,Bill.pay]
        dsimp [C,capacity] at hblock hc ⊢
        omega
      have hp := GenericBatchRAM.execute_ok exec h W B V S (b*C) (j*B) X.len cap (work b j) Q X (Y b j)
        hblock hV (by unfold MiddleBankPackingRAM.cap; omega) (ht b hb j hj)
      have hn := Nat.mul_le_mul_right V (Nat.mul_le_mul_left W (min_le_left B (S-j*B)))
      apply (seq args hp).mono _ le_rfl
      unfold count
      omega
    apply (array (by dsimp [J]; omega) hnum hbatch).mono _ le_rfl
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
    ring_nf
    omega
  apply (array (by omega) hlen hgroup).mono _ le_rfl
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  dsimp [J]
  ring_nf
  omega

def picked (B V S : ℕ) (Z : Grid.T) (d : Parts.T) :=
  let j := d.2.1/B
  let r := d.2.1%B
  let k := (d.1.2*count B S (j*B)+r)*V+d.2.2
  ((Z.look d.1.1 (Tape.empty _)).look j (Tape.empty _)).look k (0,(0:ℂ))

set_option maxHeartbeats 6000000 in
theorem scatter_ok (h : Handler ChildPort) (W B V S K N cap : ℕ) (Y : ℕ → ℕ → Data)
    (hW : 0<W) (hB : 0<B) (hV : 0<V) (hS : 0<S) (hN : N=K*capacity W V S)
    (hcap : peak W B V S N≤cap) :
    (scatter.run h ((dims W B V S,N),grid W B V S K Y)).OK (output W B V S N Y) (650*(N+1)) cap := by
  let Z := grid W B V S K Y
  let J : Join.T := ((dims W B V S,N),Z)
  let f (i : ℕ) := (output W B V S N Y).look i 0
  have hc := hcap
  unfold peak at hc
  have hn : N≤cap := by omega
  have he (i : ℕ) (hi : i<N) : (writeCell.run h (J,i)).OK (i,f i) 620 cap := by
    let d := split W V S i
    obtain ⟨hb,hl,hs,hx⟩ := parts_bounds hW hV hS (hN ▸ hi)
    obtain ⟨hj,hr,hsplit⟩ := slot_split hB hs
    have hq := Nat.div_le_self i V
    have hq2 := Nat.div_le_self (i/V) S
    have hq3 := Nat.div_le_self (i/V/S) W
    have hmod := Nat.mod_le i V
    have hmod2 := Nat.mod_le (i/V) S
    have hmod3 := Nat.mod_le (i/V/S) W
    have hp : (parts.run h (J,i)).OK d 145 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [parts,op,fst,snd,wOf,sOf,vOf,J,dims,
        Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pass,Bill.pay]
      omega
    have ha : ((Code.fork (.atom .fst) parts).run h (J,i)).OK (J,d) 147 cap :=
      pair (f:=(.atom .fst : Program (p Join w) Join)) (x:=(J,i)) (Bill.one_ok J cap) hp
    have hf (b l slot x : ℕ) (hl : l<W) (hs : slot<S) (hx : x<V) :
        (fetch.run h (J,((b,l),slot,x))).OK (picked B V S Z ((b,l),slot,x)) 450 cap := by
      let j := slot/B
      let r := slot%B
      let pos := j*B
      let c := count B S pos
      obtain ⟨hj,hr,hsum⟩ := slot_split hB hs
      have hr' : r<c := hr
      have hcnt : c≤B := min_le_left ..
      have hBnd := Nat.mul_le_mul_right B (Nat.le_of_lt hl)
      have hrow := flatLt hl hr'
      have hwide := Nat.mul_le_mul_left W hcnt
      have hwideV := Nat.mul_le_mul_right V hwide
      have hcol := flatLt hrow hx
      have hmul := Nat.mul_le_mul_left l hcnt
      have hmulV := Nat.mul_le_mul_right V (Nat.le_of_lt hrow)
      have hjj := Nat.div_le_self slot B
      change pos+r=slot at hsum
      by_cases small : B < S-(slot/B*B)
      · have ec : c=B := min_eq_left small.le
        rw [ec] at hrow hcol hmulV
        dsimp only [r,j,pos] at hrow hcol hmulV hsum
        refine ⟨?_,?_,?_,?_⟩ <;> simp [fetch,picked,count,fst,snd,op,get,bOf,sOf,vOf,J,dims,Code.run,Atom.run,NOp.run,
          Ty.blank,Bill.one,Bill.word,Bill.pass,Bill.pay,small,min_eq_left small.le]
        omega
      · have ec : c=S-pos := min_eq_right (Nat.le_of_not_gt small)
        rw [ec] at hrow hcol hmulV hmul hwide hwideV
        dsimp only [r,j,pos] at hrow hcol hmulV hmul hwide hwideV hsum
        refine ⟨?_,?_,?_,?_⟩ <;> simp [fetch,picked,count,fst,snd,op,get,bOf,sOf,vOf,J,dims,Code.run,Atom.run,NOp.run,
          Ty.blank,Bill.one,Bill.word,Bill.pass,Bill.pay,small,min_eq_right (Nat.le_of_not_gt small)]
        omega
    have done := seq ha (hf d.1.1 d.1.2 d.2.1 d.2.2 hl hs hx)
    have sat : picked B V S Z d = (i,f i) := by
      have h := write_at W B V S K i Y hW hB hV hS (hN ▸ hi)
      simpa only [f,picked,Z,d,output,Tape.look_tab,if_pos hi] using h
    rw [sat] at done
    exact done.mono (by decide) le_rfl
  have hsow := Bill.native_sow_ok (fun _ => 620) N N cap (0:ℂ) hn hn he
  have hl : ((snd (.atom .fst) : Program Join w).run h J).OK N 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hb := ((hl.pass (f:=fun l => ((snd (.atom .fst) : Program Join w).run h J).pass
    (fun k => Bill.sow l k 0 (fun i => writeCell.run h (J,i)))) (hl.pass hsow)).pay (t:=1) (Nat.zero_le cap))
  have heq : (Tape.sow N N 0 fun i => (i,f i)) = output W B V S N Y := by
    rw [Tape.sow_consecutive]
    apply Tape.ext_look (by simp [output]) (0:ℂ)
    intro i hi
    rw [Tape.look_tab,if_pos (by simpa using hi)]
  rw [heq] at hb
  exact hb.mono (by simp; omega) le_rfl

/-- All block and partial-batch outputs are computed once and combined by one
full-size scatter. Each traversal bill occurs with coefficient one. -/
theorem execute_ok {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) (h : Handler ChildPort) (W B V S K cap : ℕ) (Q : (Traversal plan).T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hV : 0<V) (hS : 0<S)
    (hN : X.len=K*capacity W V S) (hcap : peak W B V S X.len≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V S (b*capacity W V S) (j*B) X)).OK (Y b j) (work b j) cap) :
    ((execute exec).run h (packet W B V S Q X)).OK (output W B V S X.len Y)
      (700*(X.len+1)+100*(K+1)+
        K*chunks B S*(360*(W+1)*(B+1)*(V+1)+300*(W*B*V+1)+200)+
        ∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  let I := packet W B V S Q X
  have hlen : (length.run h I).OK X.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [length,len,snd,I,packet,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    unfold peak at hcap
    omega
  have hp := pair (pair (f:=(.atom .fst : Program (Input plan) Dims)) (x:=I) (Bill.one_ok (dims W B V S) cap) hlen)
    (batches_ok exec h W B V S K cap Q X Y work hW hB hV hS hN hcap ht)
  have hs := scatter_ok h W B V S K X.len cap Y hW hB hV hS hN hcap
  apply (seq hp hs).mono _ le_rfl
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  ring_nf
  omega

abbrev FinalInput (plan : Ty) := p w (Input plan)
def finishArgs {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (FinalInput plan) (AdaptiveSignedRoutingRAM.Butterfly.DirectInput .left) :=
  .fork (.atom .fst) (.fork (.comp (fst (.atom .snd)) vOf) (.comp (.atom .snd) (execute exec)))
def solve {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (FinalInput plan) Signal := (finishArgs exec).comp (.importClosed AdaptiveSignedRoutingRAM.Butterfly.direct)

/-- The remaining `tail` layers start at the physical bank width V. -/
theorem solve_ok {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) (h : Handler ChildPort) (tail W B V S : ℕ) (Q : (Traversal plan).T) (X Z : Tape ℂ) (time cap : ℕ)
    (hz : ((execute exec).run h (packet W B V S Q X)).OK Z time cap)
    (hc : Z.len+V*2^tail+tail+4≤cap) :
    ((solve exec).run h (tail,packet W B V S Q X)).OK (AdaptiveSignedRoutingRAM.Butterfly.iterLayers V Z tail)
      (time+96*(Z.len+1)*(tail+1)+20) cap := by
  let I : (FinalInput plan).T := (tail,packet W B V S Q X)
  have hw : ((Code.comp (fst (.atom .snd)) vOf : Program (FinalInput plan) w).run h I).OK V 7 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [vOf,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hz' := seq (f:=(.atom .snd : Program (FinalInput plan) (Input plan))) (x:=I) (Bill.one_ok I.2 cap) hz
  have a := pair (f:=(.atom .fst : Program (FinalInput plan) w)) (x:=I) (Bill.one_ok tail cap) (pair hw hz')
  have b := ((AdaptiveSignedRoutingRAM.Butterfly.direct_ok .left V Z tail).mono le_rfl hc).pay (t:=1) (Nat.zero_le cap)
  exact (seq a (g:=.importClosed AdaptiveSignedRoutingRAM.Butterfly.direct) b).mono (by omega) le_rfl

theorem chunks_volume {B S : ℕ} (hB : B≤S) : chunks B S*B≤2*S := by
  have hb := Nat.div_mul_le_self (S-1) B
  unfold chunks
  rw [Nat.succ_mul]
  omega

/-- Packing, allocation, inverse lookup, and the final scatter are jointly
linear in the full signal length, even for a partial last group. -/
theorem execute_linear {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) (h : Handler ChildPort) (W B V S K cap : ℕ) (Q : (Traversal plan).T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hV : 0<V)
    (hS : B≤S) (hN : X.len=K*capacity W V S) (hcap : peak W B V S X.len≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V S (b*capacity W V S) (j*B) X)).OK (Y b j) (work b j) cap) :
    ((execute exec).run h (packet W B V S Q X)).OK (output W B V S X.len Y)
      (9000*(X.len+1)+∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  have hs := hB.trans_le hS
  have hx := execute_ok exec h W B V S K cap Q X Y work hW hB hV hs hN hcap ht
  have hdim : (W+1)*(B+1)*(V+1) ≤ (2*W)*(2*B)*(2*V) := by gcongr <;> omega
  have hn : 1≤W*B*V := Nat.mul_pos (Nat.mul_pos hW hB) hV
  have h1 : 360*(W+1)*(B+1)*(V+1)+300*(W*B*V+1)+200 ≤ 4000*(W*B*V) := by
    have hdim' : 360*((W+1)*(B+1)*(V+1))≤360*((2*W)*(2*B)*(2*V)) := Nat.mul_le_mul_left 360 hdim
    nlinarith only [hdim',hn]
  have h2 : K*chunks B S*(W*B*V) ≤ 2*X.len := by
    have h := Nat.mul_le_mul_left (K*W*V) (chunks_volume hS)
    rw [hN]
    unfold capacity
    convert h using 1 <;> ring
  have h3 := Nat.mul_le_mul_left (K*chunks B S) h1
  have h4 := Nat.mul_le_mul_left 4000 h2
  have hc : 1≤capacity W V S := Nat.mul_pos (Nat.mul_pos hW hs) hV
  have hk := Nat.mul_le_mul_left K hc
  rw [Nat.mul_one,←hN] at hk
  apply hx.mono (Nat.add_le_add_right ?_ _) le_rfl
  nlinarith only [h3,h4,hk]

open AdaptiveSignedRoutingRAM.Butterfly

theorem remaining_walsh {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) (h : Handler ChildPort) (tail W B V S : ℕ) (Q : (Traversal plan).T) (X Z : Tape ℂ) (time cap : ℕ)
    (hz : ((execute exec).run h (packet W B V S Q X)).OK Z time cap)
    (hc : Z.len+V*2^tail+tail+4≤cap) (hZ : Z.len=2^tail*V) (x : ℕ) (hx : x<V) (u : AdaptiveLinearCover.Bits (Fin tail)) :
    ((solve exec).run h (tail,packet W B V S Q X)).val.look (FlatLabelConvolutionRAM.pack tail u*V+x) 0 =
      AdaptiveLinearCover.walsh (fun v => Z.look (FlatLabelConvolutionRAM.pack tail v*V+x) 0) u := by
  rw [(solve_ok exec h tail W B V S Q X Z time cap hz hc).result]
  exact FlatLabelConvolutionRAM.flat_walsh tail V Z hZ x hx u

/-- When the prepared middle transform realizes the low layers on each input
bank, the whole fixed flat solver realizes the complete unnormalized Walsh transform. -/
theorem full_walsh {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) (h : Handler ChildPort) (low tail W B S : ℕ) (Q : (Traversal plan).T) (X : Tape ℂ) (time cap : ℕ)
    (hz : ((execute exec).run h (packet W B (2^low) S Q X)).OK (iterLayers 1 X low) time cap)
    (hc : X.len+2^low*2^tail+tail+4≤cap) (hN : X.len=2^(low+tail)) (u : AdaptiveLinearCover.Bits (Fin (low+tail))) :
    ((solve exec).run h (tail,packet W B (2^low) S Q X)).val.look (FlatLabelConvolutionRAM.pack (low+tail) u) 0 =
      AdaptiveLinearCover.walsh (fun v => X.look (FlatLabelConvolutionRAM.pack (low+tail) v) 0) u := by
  have he := (solve_ok exec h tail W B (2^low) S Q X _ time cap hz (by simpa [iterLayers_len] using hc)).result
  rw [he,←one_mul (2^low),join_layers]
  simpa using FlatLabelConvolutionRAM.flat_walsh (low+tail) 1 X (by simpa using hN) 0 (by decide) u

set_option maxHeartbeats 6000000 in
/-- The full flat prepared solver has exact Walsh coefficients once the active
plan supplies row correctness and the per-batch physical traversal bills. -/
theorem solve_rows {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) (h : Handler ChildPort) (low tail W B S K cap : ℕ) (Q : (Traversal plan).T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hS : B≤S)
    (hN : X.len=K*capacity W (2^low) S) (hwhole : X.len=2^(low+tail))
    (hcap : peak W B (2^low) S X.len≤cap) (hfinal : X.len+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B) X)).OK (Y b j) (work b j) cap)
    (hY : RowWalsh low W B S K X Y) :
    let bill := (solve exec).run h (tail,packet W B (2^low) S Q X)
    bill.OK (iterLayers 1 X (low+tail))
      (9000*(X.len+1)+96*(X.len+1)*(tail+1)+20+∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap ∧
    ∀ u : AdaptiveLinearCover.Bits (Fin (low+tail)), bill.val.look (FlatLabelConvolutionRAM.pack (low+tail) u) 0 =
      AdaptiveLinearCover.walsh (fun v => X.look (FlatLabelConvolutionRAM.pack (low+tail) v) 0) u := by
  intro bill
  have hz := execute_linear exec h W B (2^low) S K cap Q X Y work hW hB (Nat.two_pow_pos _) hS hN hcap ht
  rw [output_low low W B S K X Y hW hB (hB.trans_le hS) hN hY] at hz
  refine ⟨?_,full_walsh exec h low tail W B S Q X _ cap hz hfinal hwhole⟩
  have hh := solve_ok exec h tail W B (2^low) S Q X _ _ cap hz (by simpa [iterLayers_len] using hfinal)
  have layerEq : iterLayers (2^low) (iterLayers 1 X low) tail = iterLayers 1 X (low+tail) := by
    simpa only [one_mul] using join_layers 1 low tail X
  rw [layerEq] at hh
  exact hh.mono (by rw [iterLayers_len]; omega) le_rfl

end
end Multiscale.GenericSchedulerRAM


