-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_splice_companion
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:25:28.62714+00:00
-- url     : https://prove2.me/submissions/d787f0e6-67b1-4610-80a1-f1cafc122a1f

import Definitions.hex_fc.hex_67.Def_DynApproxIdx_Main_MeasuredSpliceCompanion

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.SignatureArena (Bin cell pointer emitFields extend)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeOrderedLookup (parts)

private def Far (lo hi : ℕ) (m : ℕ→ℕ) : Expr→Prop
  | .lit _=>True
  | .reg i=>i<lo ∨ hi ≤ i
  | .load e=>Far lo hi m e ∧ (e.eval m<lo ∨ hi ≤ e.eval m)
  | .bin _ a b=>Far lo hi m a ∧ Far lo hi m b

private theorem stableRead {lo hi R : ℕ} {m m' : ℕ→ℕ} (same : ∀j,j<lo ∨ hi ≤ j → m' j=m j)
    (e : Expr) (ok : Far lo hi m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ Far lo hi m' e ∧ e.small R m' := by
  induction e with
  | lit=>exact ⟨rfl,trivial,small⟩
  | reg r=>exact ⟨same _ ok,ok,small.1,by simpa only [same _ ok] using small.2⟩
  | load a ih=>
    obtain ⟨eq,read,fit⟩:=ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa only [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib=>
    obtain ⟨ea,ra,sa⟩:=ia ok.1 small.1
    obtain ⟨eb,rb,sb⟩:=ib ok.2 small.2
    exact ⟨by simp [Expr.eval,ea,eb],⟨ra,rb⟩,sa,sb⟩
set_option linter.unnecessarySeqFocus false in
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)] <;> omega
private theorem emit (R dst p lo j : ℕ) (es : List Expr) (s : NatState)
    (regOK : dst<64) (addr : s.mem dst=p) (big : 128 ≤ p) (lower : p+lo ≤ p+j) (space : p+j+es.length<R)
    (valid : ∀ e∈es,Far (p+lo) (p+j+es.length) s.mem e ∧ e.small R s.mem) :
    ∃ d,BEval R (emitFields dst j es) s es.length d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ i,d.mem i=extend s.mem (p+j) (es.map (Expr.eval s.mem)) i := by
  induction es generalizing j s with
  | nil=>exact ⟨s,.skip _,rfl,rfl,by simp [extend]⟩
  | cons e es ih=>
    let u:=s.put (p+j) (e.eval s.mem)
    let stop:=p+j+(e::es).length
    have same (i : ℕ) (h : i<p+lo ∨ stop ≤ i) : u.mem i=s.mem i := by
      have neq : i≠p+j := by dsimp [stop] at h;omega
      simp [u,NatState.put,Function.update_of_ne neq]
    have hi : p+(j+1)+es.length=stop := by simp [stop,Nat.add_assoc,Nat.add_comm 1]
    have data (a : Expr) (ha : a∈es) :=stableRead (R:=R) same a (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    obtain ⟨d,work,di,doo,dm⟩:=ih (j+1) u ((same dst (Or.inl (by omega))).trans addr) (by omega)
      (by rw [hi];exact space) (fun a ha=>by rw [hi];exact (data a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,addr]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl regOK,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have trace : BEval R (emitFields dst j (e::es)) s (1+es.length) d := .seq store work
    refine ⟨d,by simpa [Nat.add_comm] using trace,di,doo,?_⟩
    intro i;have equal :=List.map_congr_left (f:=Expr.eval u.mem) (g:=Expr.eval s.mem) (l:=es) (fun a ha=>(data a ha).1)
    rw [dm,equal,show p+(j+1)=p+j+1 by omega];exact fresh_cons _ _ _ _ _

private theorem writer (R dst l r : ℕ) (es : List Expr) (s : NatState) (t : Tree) (addr : s.mem 24=dst)
    (big : 128 ≤ dst) (space : dst+10<R) (count : es.length=9)
    (good : ∀ e∈es,Far (dst+1) (dst+10) s.mem e ∧ e.small R s.mem)
    (matchRow : es.map (Expr.eval s.mem)=MeasuredAnchorArena.fields l r t) : Wrote R dst l r (emitFields 24 1 es) s t := by
  obtain ⟨d,work,di,doo,mem⟩:=emit R 24 dst 1 1 es s (by decide) addr big (by omega)
    (by omega) (by simpa only [count,show dst+1+9=dst+10 by omega] using good)
  rw [count] at work;rw [matchRow] at mem
  have length : (MeasuredAnchorArena.fields l r t).length=9 := by rw [←matchRow,List.length_map,count]
  refine ⟨d,work,di,doo,?_,?_⟩
  · intro j;have valid : j.val<(MeasuredAnchorArena.fields l r t).length := by rw [length];exact j.isLt
    simp [mem,extend,valid]
  · intro j outside;rw [mem];rcases outside with lt|le
    · simp [extend,show ¬dst+1 ≤ j by omega]
    · simp [extend,show dst+1 ≤ j by omega,List.getElem?_eq_none (by omega : (MeasuredAnchorArena.fields l r t).length ≤ j-(dst+1))]

private theorem farReg (R dst i : ℕ) (s : NatState) (d : 128 ≤ dst) (regId : i<64) (value : s.mem i<R) :
    Far (dst+1) (dst+10) s.mem (reg i) ∧ (reg i).small R s.mem := ⟨Or.inl (by omega),Or.inl regId,value⟩

private theorem farCell (R dst i p col val : ℕ) (s : NatState) (big : 128 ≤ dst) (r : i<64) (src : s.mem i=p)
    (heap : 128 ≤ p) (bound : p+col<R) (far : p+col<dst+1 ∨ dst+10 ≤ p+col) (value : s.mem (p+col)=val) (fit : val<R) :
    (Far (dst+1) (dst+10) s.mem (cell i col) ∧ (cell i col).small R s.mem) ∧ (cell i col).eval s.mem=val := by
  simp [Far,cell,pointer,Expr.small,Expr.eval,Op.nat,Outside,src,value];omega

private theorem sourceHead {B R top m p} (t : Bin) (s : SignatureArena.placed B R top m p t) :
    128 ≤ p ∧ p+13 ≤ top ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩

private theorem population (t : Bin) : 0<t.raw.entries.length := by
  induction t with
  | tip=>exact Nat.zero_lt_one
  | fork _ a b ia ib=>change 0<(a.raw.entries++b.raw.entries).length;rw [List.length_append];omega

private theorem source_count {B R top m p} (t : Bin) (s : SignatureArena.placed B R top m p t) : m (p+12)=t.raw.entries.length := by
  have n:=(sourceHead t s).2.2 12
  cases t <;> exact n

private theorem child_addresses {B R top m p ar} {a b : Bin} (s : SignatureArena.placed B R top m p (.fork ar a b)) :
    m (p+5)≠p ∧ m (p+6)≠p := by
  have whole:=source_count _ s
  change m (p+12)=(a.raw.entries++b.raw.entries).length at whole
  rw [List.length_append] at whole
  have lc:=source_count a s.2.2.2.1
  have rc:=source_count b s.2.2.2.2
  have pa:=population a;have pb:=population b
  constructor
  · intro eq;rw [eq] at lc;omega
  · intro eq;rw [eq] at rc;omega

private theorem record_cache {m dst l r} (t : Tree) (h : record m (dst+1) l r t) (axis : Axis) :
    m (dst+(6+axis.field))=weight axis t := by
  have a : m (dst+1+6)=weight .rows t := by cases t <;> exact h 6
  have b : m (dst+1+7)=weight .letters t := by cases t <;> exact h 7
  have c : m (dst+1+8)=weight .live t := by cases t <;> exact h 8
  cases axis with
  | rows=>change m (dst+7)=_;rw [show dst+7=dst+1+6 by omega];exact a
  | letters=>change m (dst+8)=_;rw [show dst+8=dst+1+7 by omega];exact b
  | live=>change m (dst+9)=_;rw [show dst+9=dst+1+8 by omega];exact c

private theorem leaf_words (B R top C p : ℕ) (s : NatState) (k : OrderedNameTable.Key) (n : ℕ)
    (heap : SignatureArena.placed B R top s.mem p (.tip k n)) (sb : B<R) (disjoint : top ≤ C) (space : base C p+10<R)
    (src : s.mem 23=p) (dst : s.mem 24=base C p) :
    Wrote R (base C p) (viewPtr C (s.mem (p+5))) (viewPtr C (s.mem (p+6))) leafCmd s (weighted (.tip k n)) := by
  have H:=sourceHead _ heap
  have keys:=heap.2.2.2.1
  have lo : 128 ≤ base C p := by dsimp [base];omega
  have r3 := farCell R (base C p) 23 p 3 (parts k).2.1 s lo (by decide) src H.1 (by unfold base at space;omega)
    (Or.inl (by unfold base;omega)) (H.2.2 3) (keys.2.1.trans sb)
  have r4 := farCell R (base C p) 23 p 4 (parts k).2.2 s lo (by decide) src H.1 (by unfold base at space;omega)
    (Or.inl (by unfold base;omega)) (H.2.2 4) (keys.2.2.trans sb)
  have times : Far (base C p+1) (base C p+10) s.mem (cell 23 3*cell 23 4) ∧ (cell 23 3*cell 23 4).small R s.mem :=
    ⟨⟨r3.1.1,r4.1.1⟩,r3.1.2,r4.1.2⟩
  apply writer R _ _ _ _ s _ dst lo space rfl
  · intro e mem
    simp only [leafFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h <;> subst e
    all_goals first | exact r3.1 | exact r4.1 | exact times | exact ⟨trivial,by change 0<R;omega⟩ | exact ⟨trivial,by change 1<R;omega⟩
  · have mul : (cell 23 3*cell 23 4).eval s.mem=(parts k).2.1*(parts k).2.2 := by change (cell 23 3).eval s.mem*(cell 23 4).eval s.mem=_;rw [r3.2,r4.2]
    simp only [leafFields,List.map_cons,List.map_nil,r3.2,r4.2,mul];rfl

private theorem fork_words (B R top C p ar : ℕ) (s : NatState) (a b : Bin)
    (heap : SignatureArena.placed B R top s.mem p (.fork ar a b)) (disjoint : top ≤ C) (space : base C top+10<R)
    (dst : s.mem 24=base C p) (lhs : s.mem 25=base C (s.mem (p+5))) (rhs : s.mem 26=base C (s.mem (p+6)))
    (lc : allRecords C s.mem s.mem (s.mem (p+5)) a) (rc : allRecords C s.mem s.mem (s.mem (p+6)) b)
    (fits : ∀ dim,weight dim (weighted (.fork ar a b))<R) :
    Wrote R (base C p) (viewPtr C (s.mem (p+5))) (viewPtr C (s.mem (p+6))) forkCmd s (weighted (.fork ar a b)) := by
  let l:=s.mem (p+5);let r:=s.mem (p+6)
  have H:=sourceHead _ heap
  have L:=sourceHead a heap.2.2.2.1
  have V:=sourceHead b heap.2.2.2.2
  have diff:=child_addresses heap
  change l≠p ∧ r≠p at diff
  change 128 ≤ l ∧ l+13 ≤ top ∧ _ at L
  change 128 ≤ r ∧ r+13 ≤ top ∧ _ at V
  change ∀dim,weight dim (weighted a)+weight dim (weighted b)<R at fits
  have lo (v : ℕ) : 128 ≤ base C v := by unfold base;omega
  have extent (v : ℕ) (bounded : v ≤ top) : base C v+10<R := by unfold base at *;omega
  have separated (v k : ℕ) (other : v≠p) (hk : k ≤ 9) : base C v+k<base C p+1 ∨ base C p+10 ≤ base C v+k := by
    unfold base;omega
  have dim (x : Axis) : x.field ≤ 3 := by cases x <;> decide
  have recData {t : Bin} {q : ℕ} (h : allRecords C s.mem s.mem q t) :
      record s.mem (base C q+1) (viewPtr C (s.mem (q+5))) (viewPtr C (s.mem (q+6))) (weighted t) := by cases t <;> exact h.1
  have left (x : Axis) :=farCell R (base C p) 25 (base C l) (6+x.field) (weight x (weighted a)) s (lo _) (by decide) lhs
    (lo _) (by have z:=extent l (by omega);have d:=dim x;omega) (separated _ _ diff.1 (by have d:=dim x;omega))
    (record_cache _ (recData lc) x) (by have z:=fits x;omega)
  have right (x : Axis) :=farCell R (base C p) 26 (base C r) (6+x.field) (weight x (weighted b)) s (lo _) (by decide) rhs
    (lo _) (by have z:=extent r (by omega);have d:=dim x;omega) (separated _ _ diff.2 (by have d:=dim x;omega))
    (record_cache _ (recData rc) x) (by have z:=fits x;omega)
  have r25:=farReg R (base C p) 25 s (lo p) (by decide) (by have z:=extent l (by omega);change s.mem 25=base C l at lhs;omega)
  have r26:=farReg R (base C p) 26 s (lo p) (by decide) (by have z:=extent r (by omega);change s.mem 26=base C r at rhs;omega)
  have one : (Expr.lit 1).small R s.mem := by change 1<R;omega
  have pp (j : ℕ) (h : Far (base C p+1) (base C p+10) s.mem (reg j) ∧ (reg j).small R s.mem) :
      Far (base C p+1) (base C p+10) s.mem (reg j+1) ∧ (reg j+1).small R s.mem := ⟨⟨h.1,trivial⟩,h.2,one⟩
  have plus (x : Axis) : Far (base C p+1) (base C p+10) s.mem (cell 25 (6+x.field)+cell 26 (6+x.field)) ∧
      (cell 25 (6+x.field)+cell 26 (6+x.field)).small R s.mem :=
    ⟨⟨(left x).1.1,(right x).1.1⟩,(left x).1.2,(right x).1.2⟩
  apply writer R _ _ _ _ s _ dst (lo _) (extent p (by omega)) rfl
  · intro e mem
    simp only [forkFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h <;> subst e
    all_goals first | exact ⟨trivial,one⟩ | exact (left .rows).1 | exact (left .letters).1 | exact (left .live).1 | exact pp 25 r25 | exact pp 26 r26 | exact plus .rows | exact plus .letters | exact plus .live
  · have a1:=(left .rows).2;have a2:=(left .letters).2;have a3:=(left .live).2
    have b1:=(right .rows).2;have b2:=(right .letters).2;have b3:=(right .live).2
    change (cell 25 7).eval s.mem=_ at a1;change (cell 25 8).eval s.mem=_ at a2;change (cell 25 9).eval s.mem=_ at a3
    change (cell 26 7).eval s.mem=_ at b1;change (cell 26 8).eval s.mem=_ at b2;change (cell 26 9).eval s.mem=_ at b3
    have lp : (reg 25+1).eval s.mem=viewPtr C (s.mem (p+5)) := by change s.mem 25+1=_;rw [lhs];rfl
    have rp : (reg 26+1).eval s.mem=viewPtr C (s.mem (p+6)) := by change s.mem 26+1=_;rw [rhs];rfl
    simp only [forkFields,List.map_cons,List.map_nil,lp,rp,show ∀ x y : Expr,(x+y).eval s.mem=x.eval s.mem+y.eval s.mem from fun _ _=>rfl,a1,a2,a3,b1,b2,b3];rfl

private theorem encoded_rows (t : OrderedNameTable.Node) :
    weighted (SignatureArena.encode t)=encode rowPayload (rowTree t) ∧
      (rowTree t).contents=t.contents.map (fun x=>decode x.1) := by
  induction t with
  | leaf e _=>cases e;exact ⟨rfl,rfl⟩
  | two _ _ _ a b ia ib=>simp [SignatureArena.encode,weighted,rowTree,MeasuredSequence.pair,encode,MeasuredSequence.Tree.contents,ia.1,ib.1,ia.2,ib.2]
  | three _ _ _ a b c ia ib ic=>simp [SignatureArena.encode,weighted,rowTree,MeasuredSequence.triple,encode,MeasuredSequence.Tree.contents,
      ia.1,ib.1,ic.1,ia.2,ib.2,ic.2]

private theorem balanced {t : OrderedNameTable.Node} {h : ℕ} (g : MeasuredSequence.Good OrderedNameTable.orderOps h t) :
    MeasuredSequence.Good IndexedAnchorRows.operations h (rowTree t) := by
  induction g with
  | leaf e=>cases e;exact .leaf _
  | two _ _ a b=>exact .two a b
  | three _ _ _ a b c=>exact .three a b c

private theorem read_companion (B R top C p : ℕ) (src m : ℕ→ℕ) (t : Bin)
    (heap : SignatureArena.placed B R top src p t) (bfit : B<R) (spread : base C top+10<R)
    (all : allRecords C src m p t) (fits : ∀dim,weight dim (weighted t)<R) :
    stored R m (viewPtr C p) (weighted t) := by
  induction t generalizing p with
  | tip k n=>
    have H:=sourceHead _ heap
    have row:=all.1
    have cache (a : Axis) : m (viewPtr C p+5+a.field)=weight a (weighted (.tip k n)) := by
      rw [show viewPtr C p+5+a.field=base C p+(6+a.field) by unfold viewPtr;omega];exact record_cache _ row a
    refine ⟨⟨by unfold viewPtr base;omega,by unfold viewPtr base;unfold base at spread;omega,fun a=>⟨cache a,fits a⟩⟩,
      row 0,row 4,row 5,heap.2.2.2.1.2.1.trans bfit,heap.2.2.2.1.2.2.trans bfit⟩
  | fork ar a b ia ib=>
    have H:=sourceHead _ heap
    have row:=all.1
    have cache (x : Axis) : m (viewPtr C p+5+x.field)=weight x (weighted (.fork ar a b)) := by
      rw [show viewPtr C p+5+x.field=base C p+(6+x.field) by unfold viewPtr;omega];exact record_cache _ row x
    have parent (x : Axis) : weight x (weighted a)+weight x (weighted b)<R := fits x
    have left :=ia _ heap.2.2.2.1 all.2.1 (fun x=>by have z:=parent x;omega)
    have right:=ib _ heap.2.2.2.2 all.2.2 (fun x=>by have z:=parent x;omega)
    have p4 : m (viewPtr C p+4)=viewPtr C (src (p+5)) := row 4
    have p5 : m (viewPtr C p+5)=viewPtr C (src (p+6)) := row 5
    refine ⟨⟨by unfold viewPtr base;omega,by unfold viewPtr base;unfold base at spread;omega,fun x=>⟨cache x,fits x⟩⟩,row 0,?_,by rwa [p4],by rwa [p5]⟩
    intro x;cases x <;> first | exact row 1 | exact row 2 | exact row 3

theorem solution (R : ℕ) :
    leafCmd.room ∧ forkCmd.room ∧
    (∀ (B top C p : ℕ) (s : NatState) (k : OrderedNameTable.Key) (n : ℕ), SignatureArena.placed B R top s.mem p (.tip k n) →
      B<R → top ≤ C → base C p+10<R → s.mem 23=p → s.mem 24=base C p →
      Wrote R (base C p) (viewPtr C (s.mem (p+5))) (viewPtr C (s.mem (p+6))) leafCmd s (weighted (.tip k n))) ∧
    (∀ (B top C p ar : ℕ) (s : NatState) (a b : SignatureArena.Bin), SignatureArena.placed B R top s.mem p (.fork ar a b) →
      top ≤ C → base C top+10<R → s.mem 24=base C p → s.mem 25=base C (s.mem (p+5)) → s.mem 26=base C (s.mem (p+6)) →
      allRecords C s.mem s.mem (s.mem (p+5)) a → allRecords C s.mem s.mem (s.mem (p+6)) b →
      (∀ dim,weight dim (weighted (.fork ar a b))<R) →
      Wrote R (base C p) (viewPtr C (s.mem (p+5))) (viewPtr C (s.mem (p+6))) forkCmd s (weighted (.fork ar a b))) ∧
    (∀ (B top C p : ℕ) (src m : ℕ→ℕ) (t : SignatureArena.Bin), SignatureArena.placed B R top src p t → B<R → base C top+10<R →
      allRecords C src m p t → (∀dim,weight dim (weighted t)<R) → stored R m (viewPtr C p) (weighted t)) ∧
    (∀ (t : OrderedNameTable.Node),weighted (SignatureArena.encode t)=encode rowPayload (rowTree t) ∧
      (rowTree t).contents=t.contents.map (fun x=>decode x.1) ∧ ∀ h,MeasuredSequence.Good OrderedNameTable.orderOps h t →
      MeasuredSequence.Good IndexedAnchorRows.operations h (rowTree t)) ∧
    ∀ id r d side,decode (entry id r d side).1=(r,d) := by
  refine ⟨?_,?_,fun B=>leaf_words B R,fun B=>fork_words B R,fun B=>read_companion B R,
    fun t=>⟨(encoded_rows t).1,(encoded_rows t).2,fun _ g=>balanced g⟩,?_⟩
  · unfold leafCmd leafFields;dsimp [emitFields,Cmd.room,pointer,cell,Expr.need];decide
  · unfold forkCmd forkFields;dsimp [emitFields,Cmd.room,pointer,cell,Expr.need];decide
  · intro _ _ _ s;cases s <;> rfl
