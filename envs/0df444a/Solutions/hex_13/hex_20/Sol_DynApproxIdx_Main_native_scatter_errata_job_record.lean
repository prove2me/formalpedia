-- Prove2me | solution 1 for DynApproxIdx.Main.native_scatter_errata_job_record
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:40:00.656953+00:00
-- url     : https://prove2.me/submissions/ba165088-8182-4b73-9c6d-1a295a4fff70

import Definitions.hex_17.hex_17.Def_DynApproxIdx_Main_NativeErrataJobScatterRow

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataJobScatterRow DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataRoutingNode (Task)
open DynApproxIdx.Main.NativeErrataRoutingBuild (Job data loadTask)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.SignatureArena (cell pointer)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩


private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem recordRead {R p r : ℕ} (s : NatState) (lo : 128     ≤     p) (max : p+3 < R) (rlo : r < 64) (rp : s.mem r=p)
    (j v : ℕ) (small : j < 3) (word : s.mem (p+j)=v) (fit : v < R) :
    (cell r j).small R s.mem ∧ (cell r j).eval s.mem=v := by
  have addr : (pointer r j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,rp]
  refine ⟨⟨⟨atReg s rlo (by omega) rp,by change j < R;omega⟩,?_,?_⟩,?_⟩
  · rw [addr];exact Or.inr (by omega)
  · rw [addr,word];exact fit
  · change s.mem ((pointer r j).eval s.mem)=v;rw [addr,word]

private theorem queueLen (qs : List Job) : (data qs).length=3*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => change (q.1.words++data qs).length=3*(qs.length+1);simp [Task.words,ih];omega
private theorem pull (R p : ℕ) (t : Task) (s : NatState) (pLo : 128     ≤     p) (pR : p+3 < R)
    (load : s.mem 9=p) (fits : t.low < R ∧ t.count < R ∧ t.node < R) (words : wordsAt s.mem p t.words) :
    ∃ d,BEval R loadTask s 3 d ∧ d.mem 10=t.low ∧ d.mem 11=t.count ∧ d.mem 12=t.node ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠10 → j≠11 → j≠12 → d.mem j=s.mem j := by
  let a:=s.put 10 t.low
  let b:=a.put 11 t.count
  let d:=b.put 12 t.node
  have read0 : s.mem (p+0)=t.low := words 0 (by change 0 < 3;decide)
  have read1 : a.mem (p+1)=t.count := (keep _ _ _ _ (by omega)).trans (words 1 (by change 1 < 3;decide))
  have read2 : b.mem (p+2)=t.node := (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans (words 2 (by change 2 < 3;decide)))
  have loadA : a.mem 9=p := load
  have loadB : b.mem 9=p := load
  obtain ⟨s0,v0⟩:=recordRead s pLo pR (by decide) load 0 t.low (by decide) read0 fits.1
  obtain ⟨s1,v1⟩:=recordRead a pLo pR (by decide) loadA 1 t.count (by decide) read1 fits.2.1
  obtain ⟨s2,v2⟩:=recordRead b pLo pR (by decide) loadB 2 t.node (by decide) read2 fits.2.2
  refine ⟨d,.seq (setVal s s0 v0) (.seq (setVal a s1 v1) (.seq (setVal b s2 v2) (.skip _))),?_,?_,?_,rfl,rfl,?_⟩
  · simp [d,b,a,NatState.put]
  · simp [d,b,NatState.put]
  · simp [d,NatState.put]
  · exact fun j x y z=>(keep _ _ _ _ z).trans ((keep _ _ _ _ y).trans (keep _ _ _ _ x))


private theorem dropData (xs : List Job) (i : ℕ) : (data xs).drop (3*i)=data (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [data]
    | cons x xs =>
      change (x.1.words++data xs).drop (3*(i+1))=data (xs.drop i)
      rw [List.drop_append]
      have h : x.1.words.length=3 := rfl
      rw [List.drop_eq_nil_of_le (by rw [h];omega),List.nil_append,h,show 3*(i+1)-3=3*i by omega,ih]

private theorem atTask {base : ℕ} {xs : List Job} {x : Job} (s : NatState) (i : ℕ)
    (tail : xs[i]?=some x) (all : wordsAt s.mem base (data xs)) :
    wordsAt s.mem (base+3*i) x.1.words := by
  have observed := (List.getElem?_eq_some_iff.mp tail)
  have cut : xs.drop i=x::xs.drop (i+1) := by rw [List.drop_eq_getElem_cons observed.choose,observed.choose_spec]
  intro j hj
  have sub : (data xs).drop (3*i)=x.1.words++data (xs.drop (i+1)) := by rw [dropData,cut];rfl
  have t : (data xs)[3*i+j]?=some x.1.words[j] := by
    have r := congrArg (fun z : List ℕ=>z[j]?) sub
    rw [List.getElem?_drop,List.getElem?_append_left hj,List.getElem?_eq_getElem hj] at r
    exact r
  have pos := (List.getElem?_eq_some_iff.mp t).choose
  have addr := (List.getElem?_eq_some_iff.mp t).choose_spec
  have h := all (3*i+j) pos
  rw [getElem!_pos (data xs) (3*i+j) pos,addr,←getElem!_pos x.1.words j hj] at h
  simpa [Nat.add_assoc] using h

private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2


private theorem recordRun {R dest root : ℕ} (x : Job) (s : NatState)
    (lo : 128 ≤ dest) (hi : dest+3*(position root x)+3 < R) (rootFit : root < R)
    (a : s.mem 10=x.1.low) (b : s.mem 11=x.1.count) (c : s.mem 12=x.1.node)
    (dReg : s.mem 43=dest) (rReg : s.mem 44=root) (bounds : x.1.low < R ∧ x.1.count < R ∧ x.1.node < R) :
    let p:=dest+3*(position root x)
    ∃ d,BEval R record s 4 d ∧ wordsAt d.mem p x.1.words ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠13 → (j < p ∨ p+3 ≤ j) → d.mem j=s.mem j := by
  intro p
  let u:=s.put 13 p
  let v:=u.put p x.1.low
  let w:=v.put (p+1) x.1.count
  let d:=w.put (p+2) x.1.node
  have pLow : 128 ≤ p := by dsimp [p];omega
  have pHi : p+3 < R := hi
  have code : val R s address p := by
    refine ⟨?_,?_,?_⟩
    · change s.mem 43+3*((s.mem 12-s.mem 44)/4)=p
      rw [dReg,c,rReg]
      rfl
    · exact (regVal s 43 dest (by decide) dReg (by omega)).2
    · exact ⟨by change 3 < R;omega,⟨(regVal s 12 x.1.node (by decide) c bounds.2.2).2,
         (regVal s 44 root (by decide) rReg rootFit).2⟩,by change 4 < R;omega⟩
  have first : BEval R (.set 13 address) s 1 u := putValue code
  have up : u.mem 13=p := by simp [u,NatState.put]
  have next : BEval R (.store (reg 13) (reg 10)) u 1 v :=
    storeValue (regVal u 13 p (by decide) up (by omega)) (regVal u 10 x.1.low (by decide) a bounds.1) pLow
  have vp : v.mem 13=p := (keep u p x.1.low 13 (by omega)).trans up
  have vc : v.mem 11=x.1.count := (keep u p x.1.low 11 (by omega)).trans b
  have second : BEval R (.store (reg 13+1) (reg 11)) v 1 w :=
    storeValue (addVal (regVal v 13 p (by decide) vp (by omega)) (literal v (by omega : 1 < R)))
      (regVal v 11 x.1.count (by decide) vc bounds.2.1) (by omega)
  have wp : w.mem 13=p := (keep v (p+1) x.1.count 13 (by omega)).trans vp
  have wn : w.mem 12=x.1.node := (keep v (p+1) x.1.count 12 (by omega)).trans ((keep u p x.1.low 12 (by omega)).trans c)
  have third : BEval R (.store (reg 13+2) (reg 12)) w 1 d :=
    storeValue (addVal (regVal w 13 p (by decide) wp (by omega)) (literal w (by omega : 2 < R)))
      (regVal w 12 x.1.node (by decide) wn bounds.2.2) (by omega)
  refine ⟨d,.seq first (.seq next (.seq second (.seq third (.skip _)))),?_,rfl,rfl,?_⟩
  · intro j jb
    change j < 3 at jb
    interval_cases j
    · change d.mem (p+0)=x.1.low
      simp [d,w,v,NatState.put]
    · change d.mem (p+1)=x.1.count
      simp [d,w,NatState.put]
    · change d.mem (p+2)=x.1.node
      simp [d,NatState.put]
  · intro j no off
    simp [d,w,v,u,NatState.put,Function.update_of_ne no,Function.update_of_ne (by omega : j≠p),
      Function.update_of_ne (by omega : j≠p+1),Function.update_of_ne (by omega : j≠p+2)]

theorem solution : NativeErrataJobScatterRow.Spec := by
  constructor
  · intro R queue dest root i log x s ready p
    have low:=ready.queueLo
    have high:=ready.queueHi
    obtain ⟨qReg,iReg,dReg,rReg⟩:=ready.registers
    have ib := (List.getElem?_eq_some_iff.mp ready.row).choose
    let atQ:=queue+3*i
    let a:=s.put 9 atQ
    have iv:=regVal (R:=R) s 41 i (by decide) iReg (by omega)
    have index : val R s (3*reg 41) (3*i) := by
      refine ⟨?_,by change 3 < R;omega,iv.2⟩
      change 3*s.mem 41=3*i
      rw [iReg]
    have first : BEval R (.set 9 (reg 40+3*reg 41)) s 1 a :=
      putValue (addVal (regVal s 40 queue (by decide) qReg (by omega)) index)
    have row : wordsAt a.mem atQ x.1.words := by
      intro j jb
      exact (keep s 9 atQ (atQ+j) (by dsimp [atQ];omega)).trans (atTask s i ready.row ready.queueAt j jb)
    obtain ⟨u,pull,u10,u11,u12,ip,ot,preserve⟩:=pull R atQ x.1 a (by dsimp [atQ];omega) (by dsimp [atQ];omega)
      (by simp [a,NatState.put]) ready.fields row
    have keepU (j : ℕ) (no : j∉scratch) : u.mem j=s.mem j := by
      have neq (r : ℕ) (mem : r∈scratch) : j≠r := fun eq=>no (eq ▸ mem)
      exact (preserve _ (neq 10 (by decide)) (neq 11 (by decide)) (neq 12 (by decide))).trans (keep s 9 atQ j (neq 9 (by decide)))
    obtain ⟨d,store,found,di,doo,frame⟩:=recordRun x u ready.dstLo ready.dstHi ready.rootHi u10 u11 u12
      ((keepU 43 (by decide)).trans dReg) ((keepU 44 (by decide)).trans rReg) ready.fields
    exact ⟨d,.seq (.seq first pull) store,found,di.trans ip,doo.trans ot,
      fun j no off=>(frame j (fun eq=>no (eq ▸ (by decide : 13∈scratch))) off).trans (keepU j no)⟩
  · dsimp [program,load,NativeErrataSubtreeRanks.load,loadTask,record,NativeErrataJobScatterRow.address,cmds,cell,pointer,Cmd.room,Expr.need]
    decide
