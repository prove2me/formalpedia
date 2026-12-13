-- Prove2me | Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
-- name    : DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:51:06.808844+00:00
-- url     : https://prove2.me/theorems/1150a4b3-c6c9-58f9-b22d-f1aecfafab66
-- title:
--   D module Submission.AdaptiveNative.FlatMiddleSchedulerRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2e.hex_7d.Def_DSubmissionAdaptiveNativePreparedFlatMiddleBatchRAM
import Definitions.hex_64.hex_48.Def_DSubmissionAdaptiveNativeFlatLabelConvolutionRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Scheduling every prepared middle batch on one flat Walsh tape

The outer loop divides the signal into complete blocks. Each block is split
into groups of at most B rows per label, and each traversal is materialized
once. One global scatter reads the per-batch writes in physical address order.
-/

namespace AdaptiveDFT.FlatMiddleSchedulerRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort Signal)
open MiddleGradeInjectionRAM (Data)
open MiddleBankPackingRAM (Write params count)
open PreparedFlatMiddleBatchRAM (Traversal)
noncomputable section

abbrev Program := Code false ChildPort
abbrev Dims := p (p w w) (p w w)
abbrev Input := p Dims (p Traversal Signal)
abbrev Grid := a (a (a Write))
abbrev Join := p (p Dims w) Grid
abbrev Parts := p (p w w) (p w w)
def dims (W B V S : ℕ) : Dims.T := ((W,B),V,S)
def packet (W B V S : ℕ) (Q : Traversal.T) (X : Tape ℂ) : Input.T := (dims W B V S,Q,X)
def capacity (W V S : ℕ) := W*S*V
def chunks (B S : ℕ) := (S-1)/B+1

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
def length : Program Input w := len (snd (.atom .snd))
def blocks : Program Input w := op .div length (.comp (.atom .fst) capacityCode)
def batchArgs : Program (p (p Input w) w) PreparedFlatMiddleBatchRAM.Input :=
  let original := fst (.atom .fst)
  let cfg := fst original
  let start := op .mul (snd (.atom .fst)) (cfg.comp capacityCode)
  let pos := op .mul (.atom .snd) (cfg.comp bOf)
  .fork (.fork (.fork cfg (.fork start pos)) (fst (snd original))) (snd (snd original))
def group : Program (p Input w) (a (a Write)) :=
  .tab (.comp (fst (.atom .fst)) chunksCode) (batchArgs.comp PreparedFlatMiddleBatchRAM.execute)
def batches : Program Input Grid := .tab blocks group
def prepare : Program Input Join := .fork (.fork (.atom .fst) length) batches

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
def execute : Program Input Signal := prepare.comp scatter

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

def grid (W B V S K : ℕ) (Y : ℕ → ℕ → Data) : Grid.T :=
  Tape.tab K fun b => Tape.tab (chunks B S) fun j =>
    MiddleBankPackingRAM.entries W B V S (b*capacity W V S) (j*B) (Y b j)

def split (W V S i : ℕ) : Parts.T := (((i/V/S)/W,(i/V/S)%W),(i/V)%S,i%V)

def output (W B V S N : ℕ) (Y : ℕ → ℕ → Data) : Tape ℂ :=
  Tape.tab N fun i =>
    let d := split W V S i
    MiddleBankPackingRAM.value (Y d.1.1 (d.2.1/B)) d.1.2 (d.2.1%B) d.2.2

/-- The group and position containing a physical slot, including a partial last group. -/
theorem slot_split {B S slot : ℕ} (hB : 0<B) (hs : slot<S) :
    slot/B<chunks B S ∧ slot%B<count B S (slot/B*B) ∧ slot/B*B+slot%B=slot := by
  have hdiv := Nat.div_le_div_right (show slot≤S-1 by omega) (c:=B)
  have hmod := Nat.mod_lt slot hB
  have he := Nat.div_add_mod slot B
  rw [Nat.mul_comm B] at he
  exact ⟨by unfold chunks; omega,lt_min_iff.mpr ⟨hmod,by omega⟩,he⟩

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
theorem write_at (W B V S K i : ℕ) (Y : ℕ → ℕ → Data) (hW : 0<W) (hB : 0<B) (hV : 0<V) (hS : 0<S)
    (hi : i<K*capacity W V S) :
    let d := split W V S i
    let j := d.2.1/B
    let r := d.2.1%B
    let pos := j*B
    let k := (d.1.2*count B S pos+r)*V+d.2.2
    (((grid W B V S K Y).look d.1.1 (Tape.empty _)).look j (Tape.empty _)).look k (0,0) =
      (i,MiddleBankPackingRAM.value (Y d.1.1 j) d.1.2 r d.2.2) := by
  intro d j r pos k
  obtain ⟨hb,hl,hs,hx⟩ := parts_bounds hW hV hS hi
  obtain ⟨hj,hr,he⟩ := slot_split hB hs
  have hk := flatLt (flatLt hl hr) hx
  have hq := flatParts V (d.1.2*count B S pos+r) d.2.2 hx
  have hlr := flatParts (count B S pos) d.1.2 r hr
  have ha : MiddleBankPackingRAM.address V S (d.1.1*capacity W V S) pos d.1.2 r d.2.2=i := by
    change pos+r=d.2.1 at he
    unfold MiddleBankPackingRAM.address capacity
    rw [Nat.add_assoc (d.1.2*S) pos r,he]
    have h1 := Nat.div_add_mod i V
    have h2 := Nat.div_add_mod (i/V) S
    have h3 := Nat.div_add_mod (i/V/S) W
    rw [Nat.mul_comm V] at h1
    rw [Nat.mul_comm S] at h2
    rw [Nat.mul_comm W] at h3
    change i/V/S/W*(W*S*V)+(i/V/S%W*S+i/V%S)*V+i%V=i
    calc _ = ((i/V/S/W*W+i/V/S%W)*S+i/V%S)*V+i%V := by ring
         _ = i := by rw [h3,h2,h1]
  change (((Tape.tab K _).look d.1.1 (Tape.empty _)).look j (Tape.empty _)).look k (0,(0:ℂ)) = _
  rw [Tape.look_tab,if_pos hb,Tape.look_tab,if_pos hj]
  change (Tape.tab (W*count B S pos*V) _).look k (0,0) = _
  rw [Tape.look_tab,if_pos hk]
  dsimp only [pos] at hq hlr ha
  simp only [MiddleBankPackingRAM.write,k,pos,hq.1,hq.2,hlr.1,hlr.2,ha]

/-- Polynomial bound for all indices used by scheduling, including offsets before
the final multiplication by V. -/
def peak (W B V S N : ℕ) := N+W+B+V+S+capacity W V S+W*S+W*B+W*B*V+chunks B S+20

theorem batches_ok (h : Handler ChildPort) (W B V S K cap : ℕ) (Q : Traversal.T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hV : 0<V) (hS : 0<S)
    (hN : X.len=K*capacity W V S) (hcap : peak W B V S X.len≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V S (b*capacity W V S) (j*B) X)).OK (Y b j) (work b j) cap) :
    (batches.run h (packet W B V S Q X)).OK (grid W B V S K Y)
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
  have hgroup (b : ℕ) (hb : b<K) : (group.run h (I,b)).OK
      (Tape.tab J fun j => MiddleBankPackingRAM.entries W B V S (b*C) (j*B) (Y b j))
      (56+(∑ j ∈ range J,(work b j+360*(W+1)*(B+1)*(V+1)+300*(W*B*V+1)+200))) cap := by
    have hblock := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul,←hN] at hblock
    have hsCap : S≤cap := by omega
    have hjCap : (S-1)/B+1≤cap := by change chunks B S ≤ cap; omega
    have hnum : ((Code.comp (fst (.atom .fst)) chunksCode : Program (p Input w) w).run h (I,b)).OK J 32 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [chunksCode,sOf,bOf,I,packet,dims,op,fst,snd,Code.run,Atom.run,NOp.run,
        Bill.word,Bill.one,Bill.pass,Bill.pay]
      omega
    have hbatch (j : ℕ) (hj : j<J) : ((batchArgs.comp PreparedFlatMiddleBatchRAM.execute).run h ((I,b),j)).OK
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
      have hp := PreparedFlatMiddleBatchRAM.execute_ok h W B V S (b*C) (j*B) X.len cap (work b j) Q X (Y b j)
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
theorem execute_ok (h : Handler ChildPort) (W B V S K cap : ℕ) (Q : Traversal.T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hV : 0<V) (hS : 0<S)
    (hN : X.len=K*capacity W V S) (hcap : peak W B V S X.len≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V S (b*capacity W V S) (j*B) X)).OK (Y b j) (work b j) cap) :
    (execute.run h (packet W B V S Q X)).OK (output W B V S X.len Y)
      (700*(X.len+1)+100*(K+1)+
        K*chunks B S*(360*(W+1)*(B+1)*(V+1)+300*(W*B*V+1)+200)+
        ∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  let I := packet W B V S Q X
  have hlen : (length.run h I).OK X.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [length,len,snd,I,packet,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    unfold peak at hcap
    omega
  have hp := pair (pair (f:=(.atom .fst : Program Input Dims)) (x:=I) (Bill.one_ok (dims W B V S) cap) hlen)
    (batches_ok h W B V S K cap Q X Y work hW hB hV hS hN hcap ht)
  have hs := scatter_ok h W B V S K X.len cap Y hW hB hV hS hN hcap
  apply (seq hp hs).mono _ le_rfl
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  ring_nf
  omega

abbrev FinalInput := p w Input
def finishArgs : Program FinalInput (AdaptiveSignedRoutingRAM.Butterfly.DirectInput .left) :=
  .fork (.atom .fst) (.fork (.comp (fst (.atom .snd)) vOf) (.comp (.atom .snd) execute))
def solve : Program FinalInput Signal := finishArgs.comp (.importClosed AdaptiveSignedRoutingRAM.Butterfly.direct)

/-- The remaining `tail` layers start at the physical bank width V. -/
theorem solve_ok (h : Handler ChildPort) (tail W B V S : ℕ) (Q : Traversal.T) (X Z : Tape ℂ) (time cap : ℕ)
    (hz : (execute.run h (packet W B V S Q X)).OK Z time cap)
    (hc : Z.len+V*2^tail+tail+4≤cap) :
    (solve.run h (tail,packet W B V S Q X)).OK (AdaptiveSignedRoutingRAM.Butterfly.iterLayers V Z tail)
      (time+96*(Z.len+1)*(tail+1)+20) cap := by
  let I : FinalInput.T := (tail,packet W B V S Q X)
  have hw : ((Code.comp (fst (.atom .snd)) vOf : Program FinalInput w).run h I).OK V 7 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [vOf,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hz' := seq (f:=(.atom .snd : Program FinalInput Input)) (x:=I) (Bill.one_ok I.2 cap) hz
  have a := pair (f:=(.atom .fst : Program FinalInput w)) (x:=I) (Bill.one_ok tail cap) (pair hw hz')
  have b := ((AdaptiveSignedRoutingRAM.Butterfly.direct_ok .left V Z tail).mono le_rfl hc).pay (t:=1) (Nat.zero_le cap)
  exact (seq a (g:=.importClosed AdaptiveSignedRoutingRAM.Butterfly.direct) b).mono (by omega) le_rfl

theorem chunks_volume {B S : ℕ} (hB : B≤S) : chunks B S*B≤2*S := by
  have hb := Nat.div_mul_le_self (S-1) B
  unfold chunks
  rw [Nat.succ_mul]
  omega

/-- Packing, allocation, inverse lookup, and the final scatter are jointly
linear in the full signal length, even for a partial last group. -/
theorem execute_linear (h : Handler ChildPort) (W B V S K cap : ℕ) (Q : Traversal.T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hV : 0<V)
    (hS : B≤S) (hN : X.len=K*capacity W V S) (hcap : peak W B V S X.len≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V S (b*capacity W V S) (j*B) X)).OK (Y b j) (work b j) cap) :
    (execute.run h (packet W B V S Q X)).OK (output W B V S X.len Y)
      (9000*(X.len+1)+∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  have hs := hB.trans_le hS
  have hx := execute_ok h W B V S K cap Q X Y work hW hB hV hs hN hcap ht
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

theorem remaining_walsh (h : Handler ChildPort) (tail W B V S : ℕ) (Q : Traversal.T) (X Z : Tape ℂ) (time cap : ℕ)
    (hz : (execute.run h (packet W B V S Q X)).OK Z time cap)
    (hc : Z.len+V*2^tail+tail+4≤cap) (hZ : Z.len=2^tail*V) (x : ℕ) (hx : x<V) (u : AdaptiveLinearCover.Bits (Fin tail)) :
    (solve.run h (tail,packet W B V S Q X)).val.look (FlatLabelConvolutionRAM.pack tail u*V+x) 0 =
      AdaptiveLinearCover.walsh (fun v => Z.look (FlatLabelConvolutionRAM.pack tail v*V+x) 0) u := by
  rw [(solve_ok h tail W B V S Q X Z time cap hz hc).result]
  exact FlatLabelConvolutionRAM.flat_walsh tail V Z hZ x hx u

theorem join_layers (s lo hi : ℕ) (X : Tape ℂ) :
    iterLayers (s*2^lo) (iterLayers s X lo) hi = iterLayers s X (lo+hi) := by
  induction hi with
  | zero => rfl
  | succ n ih =>
    simp only [iterLayers,ih,mul_assoc]
    rw [←pow_add]
    rfl

/-- When the prepared middle transform realizes the low layers on each input
bank, the whole fixed flat solver realizes the complete unnormalized Walsh transform. -/
theorem full_walsh (h : Handler ChildPort) (low tail W B S : ℕ) (Q : Traversal.T) (X : Tape ℂ) (time cap : ℕ)
    (hz : (execute.run h (packet W B (2^low) S Q X)).OK (iterLayers 1 X low) time cap)
    (hc : X.len+2^low*2^tail+tail+4≤cap) (hN : X.len=2^(low+tail)) (u : AdaptiveLinearCover.Bits (Fin (low+tail))) :
    (solve.run h (tail,packet W B (2^low) S Q X)).val.look (FlatLabelConvolutionRAM.pack (low+tail) u) 0 =
      AdaptiveLinearCover.walsh (fun v => X.look (FlatLabelConvolutionRAM.pack (low+tail) v) 0) u := by
  have he := (solve_ok h tail W B (2^low) S Q X _ time cap hz (by simpa [iterLayers_len] using hc)).result
  rw [he,←one_mul (2^low),join_layers]
  simpa using FlatLabelConvolutionRAM.flat_walsh (low+tail) 1 X (by simpa using hN) 0 (by decide) u

/-- Mathematical interface for a prepared batch. Each occupied output row
is the Walsh transform of the corresponding freshly packed input row. -/
def RowWalsh (low W B S K : ℕ) (X : Tape ℂ) (Y : ℕ → ℕ → Data) :=
  ∀ b<K, ∀ j<chunks B S, ∀ l<W, ∀ r<count B S (j*B), ∀ u : AdaptiveLinearCover.Bits (Fin low),
    MiddleBankPackingRAM.value (Y b j) l r (FlatLabelConvolutionRAM.pack low u) =
      AdaptiveLinearCover.walsh (fun v => MiddleBankPackingRAM.value
        (MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B) X)
        l r (FlatLabelConvolutionRAM.pack low v)) u

/-- The inverse scatter turns per-batch occupied-row Walsh correctness into
the initial segment of the full flat butterfly traversal. -/
theorem output_low (low W B S K : ℕ) (X : Tape ℂ) (Y : ℕ → ℕ → Data)
    (hW : 0<W) (hB : 0<B) (hS : 0<S) (hN : X.len=K*capacity W (2^low) S)
    (hY : RowWalsh low W B S K X Y) :
    output W B (2^low) S X.len Y = iterLayers 1 X low := by
  let V := 2^low
  have hV : 0<V := Nat.two_pow_pos _
  apply Tape.ext_look (by simp [output,iterLayers_len]) (0:ℂ)
  intro i hi
  have hi' : i<X.len := hi
  let d := split W V S i
  let j := d.2.1/B
  let r := d.2.1%B
  obtain ⟨hb,hl,hs,hx⟩ := parts_bounds hW hV hS (hN ▸ hi')
  obtain ⟨hj,hr,hslot⟩ := slot_split hB hs
  have hrB : r<B := (lt_min_iff.mp hr).1
  let u := (FlatLabelConvolutionRAM.packEquiv low).symm ⟨d.2.2,hx⟩
  have hu : FlatLabelConvolutionRAM.pack low u=d.2.2 :=
    congrArg Fin.val ((FlatLabelConvolutionRAM.packEquiv low).apply_symm_apply ⟨d.2.2,hx⟩)
  have hin := hY d.1.1 hb j hj d.1.2 hl r hr u
  let base := i/V
  have ha (z : ℕ) : MiddleBankPackingRAM.address V S (d.1.1*capacity W V S) (j*B) d.1.2 r z=base*V+z := by
    change j*B+r=d.2.1 at hslot
    unfold MiddleBankPackingRAM.address capacity
    rw [Nat.add_assoc (d.1.2*S) (j*B) r,hslot]
    have h2 := Nat.div_add_mod (i/V) S
    have h3 := Nat.div_add_mod (i/V/S) W
    rw [Nat.mul_comm S] at h2
    rw [Nat.mul_comm W] at h3
    change i/V/S/W*(W*S*V)+(i/V/S%W*S+i/V%S)*V+z=(i/V)*V+z
    calc _ = ((i/V/S/W*W+i/V/S%W)*S+i/V%S)*V+z := by ring
         _ = _ := by rw [h3,h2]
  have arg (v : AdaptiveLinearCover.Bits (Fin low)) :
      MiddleBankPackingRAM.value (MiddleBankPackingRAM.packed W B V S (d.1.1*capacity W V S) (j*B) X)
        d.1.2 r (FlatLabelConvolutionRAM.pack low v) = X.look (base*V+FlatLabelConvolutionRAM.pack low v) 0 := by
    have hb' : d.1.2<W := hl
    have hr' : r<count B S (j*B) := hr
    have hx' : FlatLabelConvolutionRAM.pack low v<V := FlatLabelConvolutionRAM.pack_lt ..
    simp [MiddleBankPackingRAM.value,MiddleBankPackingRAM.packed,Tape.look_tab,hb',hrB,hx',hr',ha]
  have htotal : X.len = (K*W*S)*V := by rw [hN]; simp [capacity,V,Nat.mul_assoc]
  have hbase : base<K*W*S := (Nat.div_lt_iff_lt_mul hV).2 (htotal ▸ hi')
  have hblock : (base+1)*(1*2^low)≤X.len := by
    rw [one_mul,htotal]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hbase)
  have hat := FlatLabelConvolutionRAM.block_walsh 1 low X base 0 (by decide) hblock u
  simp only [one_mul,mul_one,add_zero] at hat
  have hi'' : base*V+d.2.2=i := by simpa [base,d,split,Nat.mul_comm V] using Nat.div_add_mod i V
  change (Tape.tab X.len _).look i 0=_
  rw [Tape.look_tab,if_pos hi']
  change MiddleBankPackingRAM.value (Y d.1.1 j) d.1.2 r d.2.2=_
  rw [←hu,hin]
  change AdaptiveLinearCover.walsh (fun v => MiddleBankPackingRAM.value
    (MiddleBankPackingRAM.packed W B V S (d.1.1*capacity W V S) (j*B) X) d.1.2 r (FlatLabelConvolutionRAM.pack low v)) u=_
  simp_rw [arg]
  rw [←hat]
  rw [hu]
  exact congrArg (fun k => (iterLayers 1 X low).look k 0) hi''

set_option maxHeartbeats 1800000 in
/-- The full flat prepared solver has exact Walsh coefficients once the active
plan supplies row correctness and the per-batch physical traversal bills. -/
theorem solve_rows (h : Handler ChildPort) (low tail W B S K cap : ℕ) (Q : Traversal.T) (X : Tape ℂ)
    (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ) (hW : 0<W) (hB : 0<B) (hS : B≤S)
    (hN : X.len=K*capacity W (2^low) S) (hwhole : X.len=2^(low+tail))
    (hcap : peak W B (2^low) S X.len≤cap) (hfinal : X.len+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B) X)).OK (Y b j) (work b j) cap)
    (hY : RowWalsh low W B S K X Y) :
    let bill := solve.run h (tail,packet W B (2^low) S Q X)
    bill.OK (iterLayers 1 X (low+tail))
      (9000*(X.len+1)+96*(X.len+1)*(tail+1)+20+∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap ∧
    ∀ u : AdaptiveLinearCover.Bits (Fin (low+tail)), bill.val.look (FlatLabelConvolutionRAM.pack (low+tail) u) 0 =
      AdaptiveLinearCover.walsh (fun v => X.look (FlatLabelConvolutionRAM.pack (low+tail) v) 0) u := by
  intro bill
  have hz := execute_linear h W B (2^low) S K cap Q X Y work hW hB (Nat.two_pow_pos _) hS hN hcap ht
  rw [output_low low W B S K X Y hW hB (hB.trans_le hS) hN hY] at hz
  refine ⟨?_,full_walsh h low tail W B S Q X _ cap hz hfinal hwhole⟩
  have hh := solve_ok h tail W B (2^low) S Q X _ _ cap hz (by simpa [iterLayers_len] using hfinal)
  have layerEq : iterLayers (2^low) (iterLayers 1 X low) tail = iterLayers 1 X (low+tail) := by
    simpa only [one_mul] using join_layers 1 low tail X
  rw [layerEq] at hh
  exact hh.mono (by rw [iterLayers_len]; omega) le_rfl

/-- For the rounded middle capacity B ≤ slots ≤ 2B there are at most two
prepared traversals per full label block. -/
theorem chunks_le_two {B S : ℕ} (hB : 0<B) (hS : S≤2*B) : chunks B S≤2 := by
  have h : S-1 < 2*B := by omega
  have q := (Nat.div_lt_iff_lt_mul hB).2 h
  unfold chunks
  omega

/-- The scheduler's own word bound is linear in the signal length on every
nonempty complete-block layout. The traversal supplies its separate peak. -/
theorem peak_linear {W B V S K N : ℕ} (hW : 0<W) (hB : 0<B) (hV : 0<V) (hS : B≤S) (hK : 0<K)
    (hN : N=K*capacity W V S) : peak W B V S N≤10*N+20 := by
  have hsp := hB.trans_le hS
  have hc := Nat.mul_le_mul_right (capacity W V S) hK
  rw [Nat.one_mul,←hN] at hc
  have hws : W*S≤capacity W V S := by simpa only [capacity,Nat.mul_one] using Nat.mul_le_mul_left (W*S) hV
  have hw : W≤W*S := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left W hsp
  have hs : S≤W*S := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hW
  have hv : V≤capacity W V S := by simpa only [capacity,Nat.one_mul] using Nat.mul_le_mul_right V (Nat.mul_pos hW hsp)
  have hwb := Nat.mul_le_mul_left W hS
  have hwbv : W*B*V≤capacity W V S := Nat.mul_le_mul_right V hwb
  have hj := Nat.div_le_self (S-1) B
  have hchunks : chunks B S≤S := by unfold chunks; omega
  unfold peak
  omega

end
end AdaptiveDFT.FlatMiddleSchedulerRAM


