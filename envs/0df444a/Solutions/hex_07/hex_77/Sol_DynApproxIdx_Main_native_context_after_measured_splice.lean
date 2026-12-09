-- Prove2me | solution 1 for DynApproxIdx.Main.native_context_after_measured_splice
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:27:33.879571+00:00
-- url     : https://prove2.me/submissions/022df15f-4eb4-4643-9fbe-581e0348c0ac

import Definitions.hex_75.hex_64.Def_DynApproxIdx_Main_PreparedParseContexts
import Theorems.hex_76.hex_7c.Thm_DynApproxIdx_Main_native_retained_parse_contexts
import Theorems.hex_44.hex_bd.Thm_DynApproxIdx_Main_native_parse_info_companion
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynApproxIdx.Main DynApproxIdx.Main.PreparedParseContexts DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.MeasuredAnchorRAMLookup (weight Axis)
open DynApproxIdx.Main.MeasuredSpliceCompanion (weighted)
open DynApproxIdx.Main.NativeCompanionReplay (summary)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
private theorem facts {a : Arena} (ok : Enough a) :
    a.B<a.R ∧ 128 ≤ a.limit ∧ a.limit ≤ a.C ∧ a.C+32*a.limit+32 ≤ a.jobs ∧ a.jobs+a.limit+1<a.R ∧ a.heightBound+1<a.R := ok
private theorem header {B R hi m p} (t : Bin) (s : placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩
private theorem keys_unique {x y : OrderedNameTable.Key} (h : NativeOrderedLookup.parts x=NativeOrderedLookup.parts y) : x=y := by
  cases x <;> cases y <;> simp_all [NativeOrderedLookup.parts]
private theorem unique_shape {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
    ∀u,SignatureArena.placed B R hi m p u → t=u := by
  induction t generalizing p with
  | tip k id=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip key n=>
      have other:=(header _ found).2.2
      have n1 : m (p+1)=id := row 1
      have n2 : m (p+1)=n :=other 1
      have e1 : m (p+2)=(NativeOrderedLookup.parts k).1 := row 2
      have e2 : m (p+2)=(NativeOrderedLookup.parts key).1 :=other 2
      have f1 : m (p+3)=(NativeOrderedLookup.parts k).2.1 := row 3
      have f2 : m (p+3)=(NativeOrderedLookup.parts key).2.1 :=other 3
      have g1 : m (p+4)=(NativeOrderedLookup.parts k).2.2 := row 4
      have g2 : m (p+4)=(NativeOrderedLookup.parts key).2.2 :=other 4
      obtain rfl : k=key := keys_unique (Prod.ext (e1.symm.trans e2) (Prod.ext (f1.symm.trans f2) (g1.symm.trans g2)))
      rw [n1.symm.trans n2]
    | fork ar a b=>have x : m p=0 :=row 0;have y : m p=1 :=(header _ found).2.2 0;omega
  | fork ar a b ia ib=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip k n=>have x : m p=1 :=row 0;have y : m p=0 :=(header _ found).2.2 0;omega
    | fork n x y=>
      have l:=ia s.2.2.2.1 x found.2.2.2.1
      have r:=ib s.2.2.2.2 y found.2.2.2.2
      have e : m (p+7)=ar := row 7;have f : m (p+7)=n :=(header _ found).2.2 7
      rw [l,r,e.symm.trans f]


private theorem sizes (dec : ℕ→ParseSymbol) (t : Bin) :
    (word dec t).length=size t ∧ size t=weight .rows (weighted t) ∧ word dec t≠[] := by
  induction t with
  | tip=>simp [word,size,weighted,weight]
  | fork deg a b ia ib=>simp [word,size,weighted,weight,ia,ib]

private theorem decoder_names (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    ∀z∈word dec t,dec (name z)=z := by
  induction t with
  | tip k id=>intro s hs;have eq : s=dec id := List.mem_singleton.mp hs;subst s;rw [good.1]
  | fork deg a b ia ib=>
    intro z h;rcases List.mem_append.mp h with l|r
    · exact ia good.1 z l
    · exact ib good.2 z r
private theorem injNames (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    ∀z∈word dec t,∀v∈word dec t,name z=name v → z=v := by
  intro z hz v hv eq;have inv:=decoder_names op dec name t good
  exact (inv z hz).symm.trans ((congrArg dec eq).trans (inv v hv))

private theorem actualSummary (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    summary (NativeParseInfo.kind op) t=numeric op name (word dec t) := by
  induction t with
  | tip k id=>
    obtain ⟨nm,raw,flag⟩:=good
    rw [summary,word,raw,flag];simpa only [nm,numeric] using native_parse_info_companion.2.1 op name (dec id)
  | fork ar a b ia ib=>
    rw [summary,word,ia good.1,ib good.2]
    exact native_parse_info_companion.2.2 op name (word dec a) (word dec b) (sizes dec a).2.2 (sizes dec b).2.2
      (injNames op dec name (.fork ar a b) good)

private theorem fullBudget (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) {B R top m p} (t : Bin)
    (heap : placed B R top m p t) (good : faithful op dec name t) (pop : weight .rows (weighted t)<R) (letters : weight .letters (weighted t)<R) :
    Budget R name (word dec t) := by
  refine ⟨(sizes dec t).1.trans_lt ((sizes dec t).2.1.trans_lt pop),?_,?_,injNames op dec name t good⟩
  · have eq : (fragmentSpelling (word dec t)).length=weight .letters (weighted t) := by
      clear heap pop letters
      induction t with
      | tip k id=>simpa [word,fragmentSpelling,weight,weighted,MeasuredAnchorRAMLookup.rowPayload] using good.2.1.symm
      | fork ar a b ia ib=>simp [word,fragmentSpelling,List.flatMap_append,weighted,weight,←ia good.1,←ib good.2]
    exact eq.trans_lt letters
  · clear pop letters
    induction t generalizing p with
    | tip k id=>
      intro z mem;have eq : z=dec id := List.mem_singleton.mp mem;subst z;rw [good.1];exact heap.2.2.2.2
    | fork ar a b ia ib=>
      intro z hz;rcases List.mem_append.mp hz with l|r
      · exact ia heap.2.2.2.1 good.1 z l
      · exact ib heap.2.2.2.2 good.2 z r

private theorem tree_ready (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (a : Arena) (top q : ℕ)
    (m : ℕ→ℕ) (done : Finset ℕ) (en : Enough a) (cap : top ≤ a.limit) (after : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ q)
    (store : Healthy (NativeParseInfo.kind op) a top m done) (p : ℕ) (t : Bin) (heap : placed a.B a.R top m p t)
    (good : faithful op dec name t) (ready : p∈done) (pop : weight .rows (weighted t)<a.R)
    (current : ℕ→ℕ) (agree : ∀j,128 ≤ j → current j=m j) :
    treeAt a.R a.C q (fun z=>numeric op name (word dec z)) current p t := by
  have H:=facts en
  obtain ⟨known,placedK,record,child⟩:=store.1 p ready
  obtain rfl:=unique_shape t heap known placedK
  have P:=header t heap
  have own : NativeParseInfo.stored current (NativeContextRead.base a.C p) (numeric op name (word dec t)) := by
    rw [←actualSummary op dec name t good]
    intro j hj;exact (agree _ (by unfold NativeContextRead.base;omega)).trans (record.2 j hj)
  have sizeCount : (numeric op name (word dec t)).count=size t := by exact (sizes dec t).1
  have addresses : p+7 ≤ q ∧ 128 ≤ NativeContextRead.base a.C p ∧ NativeContextRead.base a.C p+19 ≤ q := by
    unfold MeasuredSpliceCompanion.base at after;unfold NativeContextRead.base;omega
  cases t with
  | tip k id=>exact ⟨P.1,addresses.1,addresses.2.1,addresses.2.2,own,sizeCount,(sizes dec _).2.1.trans_lt pop,trivial⟩
  | fork deg l r=>
    refine ⟨P.1,addresses.1,addresses.2.1,addresses.2.2,own,sizeCount,(sizes dec _).2.1.trans_lt pop,?_⟩
    have hL:=header _ heap
    change treeAt _ _ _ _ current (current (p+5)) _ ∧ treeAt _ _ _ _ current (current (p+6)) _
    rw [agree _ (by omega),agree _ (by omega)]
    change weight .rows (weighted l)+weight .rows (weighted r)<a.R at pop
    exact ⟨tree_ready op dec name a top q m done en cap after store _ l heap.2.2.2.1 good.1 child.1 (by omega) current agree,
      tree_ready op dec name a top q m done en cap after store _ r heap.2.2.2.2 good.2 child.2 (by omega) current agree⟩
termination_by t

private theorem putReg {R r i v : ℕ} {s : NatState} (src : i<64) (val : s.mem i=v) (room : v<R) :
    BEval R (.set r (reg i)) s 1 (s.put r v) := by subst v;exact .set ⟨Or.inl src,room⟩
private def configured (C q p n : ℕ) (s : NatState) := ((((s.put 36 C).put 37 q).put 38 p).put 39 n).put 40 0
private theorem setup_run (R C q p n : ℕ) (s : NatState) (c : s.mem 57=C) (dest : s.mem 60=q) (source : s.mem 54=p) (ordinal : s.mem 61=n)
    (fit : C<R ∧ q<R ∧ p<R ∧ n<R) : BEval R setup s 5 (configured C q p n s) := by
  let t:=s.put 36 C;let u:=t.put 37 q;let v:=u.put 38 p;let z:=v.put 39 n
  have t1 : BEval R (.set 36 (reg 57)) s 1 t := putReg (by decide) c fit.1
  have t2 : BEval R (.set 37 (reg 60)) t 1 u := putReg (by decide) (by simpa [t,NatState.put] using dest) fit.2.1
  have t3 : BEval R (.set 38 (reg 54)) u 1 v := putReg (by decide) (by simpa [u,t,NatState.put] using source) fit.2.2.1
  have t4 : BEval R (.set 39 (reg 61)) v 1 z := putReg (by decide) (by simpa [v,u,t,NatState.put] using ordinal) fit.2.2.2
  have t5 : BEval R (.set 40 0) z 1 (z.put 40 0) := .set (by change 0<R;omega)
  exact .seq t1 (.seq t2 (.seq t3 (.seq t4 t5)))

private theorem setupSame (C q p n : ℕ) (s : NatState) (j : ℕ) (clear : j<36 ∨ 40<j) :
    (configured C q p n s).mem j=s.mem j := by
  simp [configured,NatState.put,Function.update_of_ne,show j≠36 by omega,show j≠37 by omega,show j≠38 by omega,
    show j≠39 by omega,show j≠40 by omega]
private theorem valid_command (op : FragmentPass) (rev : Bool) : (PreparedParseContexts.program op rev).room := by
  have setupSmall : setup.room := by unfold setup;dsimp [Cmd.room,Expr.need];decide
  exact ⟨setupSmall,⟨by decide,by decide⟩,native_retained_parse_contexts.1.2 _ _,⟨by decide,by decide⟩⟩

private theorem weights_fit {R p : ℕ} {m : ℕ→ℕ} (t : MeasuredAnchorRAMLookup.Tree) (repr : MeasuredAnchorRAMLookup.stored R m p t) :
    ∀ axis,weight axis t<R := by cases t <;> exact fun d=>(repr.1.2.2 d).2

private theorem read_context (op : FragmentPass) (rev : Bool) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ)
    (a : Arena) (top words q n : ℕ) (x : OrderedNameTable.Table) (done : Finset ℕ) (s : NatState)
    (en : Enough a) (space : top+words ≤ a.limit) (after : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ q) (outfit : q+19<a.R) (rankfit : n<a.R)
    (res : NativeMeasuredSplice.Result (NativeParseInfo.kind op) a top words x done s)
    (valid : ∀t∈x,faithful op dec name (SignatureArena.encode t)) (c57 : s.mem 57=a.C) (c60 : s.mem 60=q) (c61 : s.mem 61=n) :
    ∃ k d,BEval a.R (PreparedParseContexts.program op rev) s k d ∧ k ≤ elapsed x ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 39=0 ∧ accumulator a.R q d.mem (d.mem 40) (optionalSummary op name (slice rev (symbols dec x) n)) ∧
      ∀j,¬disturbed q j → d.mem j=s.mem j := by
  have H:=facts en
  obtain ⟨cursor,heap,ready,health,caches⟩:=res
  let p:=s.mem 54
  let u:=configured a.C q p n s
  have pfit : p<a.R := by
    cases x with
    | none=>change p=0 at heap;omega
    | some t=>have P:=header _ heap;change 128 ≤ p ∧ p+13≤top+words ∧ _ at P;omega
  have first:=setup_run a.R a.C q p n s c57 c60 rfl c61 ⟨by omega,by omega,pfit,rankfit⟩
  have c36 : u.mem 36=a.C := by simp [u,configured,NatState.put]
  have c37 : u.mem 37=q := by simp [u,configured,NatState.put]
  have c38 : u.mem 38=p := by simp [u,configured,NatState.put]
  have c39 : u.mem 39=n := by simp [u,configured,NatState.put]
  have c40 : u.mem 40=0 := by simp [u,configured,NatState.put]
  have src (j : ℕ) (big : 128 ≤ j) : u.mem j=s.mem j := setupSame _ _ _ _ _ j (by omega)
  have cond : (Expr.lit 0).small a.R u.mem ∧ (reg 38).small a.R u.mem :=
    ⟨by change 0<a.R;omega,Or.inl (by decide),by change u.mem 38<a.R;omega⟩
  have safe (j : ℕ) (avoid : ¬disturbed q j) : j∉scratch ∧ (j<36 ∨ 40<j) ∧ (j<q+10 ∨ q+19≤j) := by
    have sc : j∉scratch := fun h=>avoid (Or.inl h)
    have no36 : j≠36 := fun h=>avoid (Or.inr (Or.inl h))
    have no37 : j≠37 := fun h=>avoid (Or.inr (Or.inr (Or.inl h)))
    have spare : ¬(q+10 ≤ j ∧ j<q+19) := fun h=>avoid (Or.inr (Or.inr (Or.inr h)))
    have no38 : j≠38 := fun h=>by subst j;exact sc (by decide)
    have no39 : j≠39 := fun h=>by subst j;exact sc (by decide)
    have no40 : j≠40 := fun h=>by subst j;exact sc (by decide)
    exact ⟨sc,by omega,by omega⟩
  cases x with
  | none=>
    change p=0 at heap
    let d:=u.put 39 0
    have branch : BEval a.R (.set 39 0) u 1 d := .set (by change 0<a.R;omega)
    have test : (reg 38).eval u.mem ≤ (Expr.lit 0).eval u.mem := by change u.mem 38 ≤ 0;omega
    refine ⟨_,d,.seq first (.no cond test branch),by decide,rfl,rfl,by simp [d,NatState.put],?_,?_⟩
    · have off : d.mem 40=0 := by simpa [d,NatState.put] using c40
      cases rev <;> simpa [symbols,slice,optionalSummary,accumulator] using off
    · intro j avoid;have f:=safe j avoid
      have neq : j≠39 := by omega
      have off : d.mem j=u.mem j := by simp [d,NatState.put,Function.update_of_ne neq]
      exact off.trans (setupSame _ _ _ _ _ _ f.2.1)
  | some t=>
    have h:=valid t (by simp)
    have nativeRows:=caches.1
    have span:=weights_fit _ nativeRows Axis.letters
    have count:=weights_fit _ nativeRows Axis.rows
    have physical:=tree_ready op dec name a (top+words) q s.mem done en space after health p (SignatureArena.encode t) heap h ready count u.mem src
    have budget:=fullBudget op dec name _ heap h count span
    have P:=header _ heap
    have on : (Expr.lit 0).eval u.mem<(reg 38).eval u.mem := by change 0<u.mem 38;change 128 ≤ p ∧ _ at P;omega
    obtain ⟨j,d,cst,act,di,doo,done,sliceOut,frame⟩:=native_retained_parse_contexts.2 op rev a.R a.C q p n dec name _ u
      (by unfold MeasuredSpliceCompanion.base at after;omega) outfit rankfit c36 c37 c38 c39 c40 physical budget
    refine ⟨_,d,.seq first (.yes cond on act),?_,di,doo,done,sliceOut,?_⟩
    · change 5+(1+j) ≤ 48*(NativeContextRead.height (SignatureArena.encode t)+1)+7;omega
    · intro i avoid;have f:=safe i avoid;exact (frame i f.1 f.2.2).trans (setupSame _ _ _ _ _ i f.2.1)

private theorem move_acc {w : ℕ} (a : Arena) (q : ℕ) (p : ℕ) (ans : Option NativeParseInfo.Summary) (m : ℕ→ℕ) (z : ℕ→BitVec w)
    (old : accumulator a.R q m p ans) (equal : ∀i,Outside 64 i → (z i).toNat=m i) : accumulator a.R q (fun i=>(z i).toNat) p ans := by
  cases ans with
  | none=>exact old
  | some x=>
    obtain ⟨pos,cap,rec,location⟩:=old
    exact ⟨pos,cap,fun j h=>(equal _ (Or.inr (by omega))).trans (rec j h),location⟩

theorem solution (op : FragmentPass) (rev : Bool) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (a : Arena)
    (top words q n : ℕ) (x : OrderedNameTable.Table) (done : Finset ℕ) :
    (PreparedParseContexts.program op rev).room ∧
    (Enough a → top+words ≤ a.limit → MeasuredSpliceCompanion.base a.C a.limit+32 ≤ q → q+19<a.R → n<a.R →
    ∀s : NatState,NativeMeasuredSplice.Result (NativeParseInfo.kind op) a top words x done s →
    (∀t∈x,faithful op dec name (SignatureArena.encode t)) → s.mem 57=a.C → s.mem 60=q → s.mem 61=n →
    (∃ k d,BEval a.R (PreparedParseContexts.program op rev) s k d ∧ k ≤ elapsed x ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 39=0 ∧ accumulator a.R q d.mem (d.mem 40) (optionalSummary op name (slice rev (symbols dec x) n)) ∧
      ∀j,¬disturbed q j → d.mem j=s.mem j) ∧
    ∀ (σ w : ℕ),a.R=cap σ → 8*((PreparedParseContexts.program op rev).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((PreparedParseContexts.program op rev).emit.code pc) → Matches s (view c) →
      ∃ steps,steps ≤ ((PreparedParseContexts.program op rev).emit.size+2)*elapsed x ∧ let out:=run P ω c steps
        out.pc=pc+(PreparedParseContexts.program op rev).emit.size ∧ (out.mem 39).toNat=0 ∧
        accumulator a.R q (fun i=>(out.mem i).toNat) (out.mem 40).toNat (optionalSummary op name (slice rev (symbols dec x) n)) ∧
        out.input=c.input ∧ out.output=c.output ∧ (∀j,Outside 64 j → ¬disturbed q j → out.mem j=c.mem j) ∧
        (∀j,j<steps → ¬IsCompleted P (run P ω c j)) ∧ ∀ j ≤ steps,(run P ω c j).coinPos=c.coinPos) := by
  refine ⟨valid_command op rev,?_⟩
  intro en space after outfit rankfit s ready valid c57 c60 c61
  obtain ⟨k,d,play,cost,di,doo,zero,answer,frame⟩:=read_context op rev dec name a top words q n x done s en space after outfit rankfit ready valid c57 c60 c61
  refine ⟨⟨k,d,play,cost,di,doo,zero,answer,frame⟩,?_⟩
  intro σ w scale width P ω pc c entry code start
  rw [scale] at play
  obtain ⟨steps,time,finish,matched,mid,coin⟩:=native_command_link _ (valid_command op rev) σ w width s d k play P ω pc c entry code start
  refine ⟨steps,time.trans (Nat.mul_le_mul_left _ cost),finish,(matched.mem 39 (Or.inl (by decide))).trans zero,?_,
    matched.input.trans (di.trans start.input.symm),matched.output.trans (doo.trans start.output.symm),
    fun j ext h=>BitVec.eq_of_toNat_eq ((matched.mem j ext).trans ((frame j h).trans (start.mem j ext).symm)),
    fun j h=>(mid j h).2.2,fun j h=>(coin j h).1⟩
  rw [show ((run P ω c steps).mem 40).toNat=d.mem 40 from matched.mem 40 (Or.inl (by decide))]
  exact move_acc a q _ _ _ _ answer matched.mem
