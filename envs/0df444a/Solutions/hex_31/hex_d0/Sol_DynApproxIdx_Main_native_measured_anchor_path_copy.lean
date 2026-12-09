-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_anchor_path_copy
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:58:50.382629+00:00
-- url     : https://prove2.me/submissions/5b18d32c-154c-4cdd-8ed8-40999211ea5e

import Definitions.hex_04.hex_a3.Def_DynApproxIdx_Main_MeasuredAnchorPathCopy
import Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorArena DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.MeasuredAnchorPathCopy
open DynApproxIdx.Main.SignatureArena (emitFields SafeRead extend pointer cell)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
private theorem transferRead {p R} {m m' : ℕ → ℕ} (same : ∀ i, i<p → m' i=m i)
    (e : Expr) (ok : SafeRead p m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ SafeRead p m' e ∧ e.small R m' := by
  induction e with
  | lit => exact ⟨rfl,trivial,small⟩
  | reg r => exact ⟨same _ ok,ok,small.1,by simpa [same _ ok] using small.2⟩
  | load a ih =>
    obtain ⟨eq,read,fit⟩ := ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib =>
    have ⟨eq,ra,sa⟩ := ia ok.1 small.1
    have ⟨eb,rb,sb⟩ := ib ok.2 small.2
    exact ⟨by simp [Expr.eval,eq,eb],⟨ra,rb⟩,sa,sb⟩
set_option linter.unnecessarySeqFocus false in
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)] <;> omega
private theorem emit_run (R p dst j : ℕ) (ls : List Expr) (s : NatState)
    (dstSmall : dst<64) (base : s.mem dst=p) (big : 128 ≤ p) (space : p+j+ls.length<R)
    (valid : ∀ e∈ls, SafeRead p s.mem e ∧ e.small R s.mem) :
    ∃ t, BEval R (emitFields dst j ls) s ls.length t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, t.mem i=extend s.mem (p+j) (ls.map (Expr.eval s.mem)) i := by
  induction ls generalizing s j with
  | nil => exact ⟨s,.skip _,rfl,rfl,fun i => by simp [extend]⟩
  | cons e es ih =>
    let u := s.put (p+j) (e.eval s.mem)
    have preserve (i : ℕ) (h : i<p) : u.mem i=s.mem i := by
      simp [u,NatState.put,Function.update_of_ne (by omega : i≠p+j)]
    have get (a : Expr) (ha : a∈es) := transferRead (R:=R) preserve a
      (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    have b : u.mem dst=p := (preserve _ (by omega)).trans base
    have len : p+(j+1)+es.length < R := by simpa [Nat.add_assoc,Nat.add_comm 1] using space
    obtain ⟨v,tr,vin,vout,vm⟩ := ih (j+1) u b len (fun a ha => (get a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,base]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl dstSmall,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have run : BEval R (emitFields dst j (e::es)) s (1+es.length) v := .seq store tr
    refine ⟨v,by simpa [Nat.add_comm] using run,vin,vout,?_⟩
    intro i
    have ms : es.map (Expr.eval u.mem) = es.map (Expr.eval s.mem) :=
      List.map_congr_left (fun a ha => (get a ha).1)
    rw [vm,ms,show p+(j+1)=p+j+1 by omega]
    exact fresh_cons _ _ _ _ _

private theorem preserved {R top next m m' p} (t : Tree) (g : placed R top m p t) (after : top ≤ next)
    (eq : ∀ i,128  ≤  i → i<top → m' i=m i) : placed R next m' p t := by
  induction t generalizing p with
  | leaf a=>
    obtain ⟨lo,cap,row,valid,f,l⟩:=g
    refine ⟨lo,by omega,?_,valid,f,l⟩
    intro j;have sz:=j.isLt
    rw [eq _ (by omega) (by omega)];exact row j
  | fork a b ia ib=>
    obtain ⟨lo,cap,row,valid,l,r⟩:=g
    have ll:=eq (p+4) (by omega) (by omega)
    have rr:=eq (p+5) (by omega) (by omega)
    refine ⟨lo,by omega,?_,valid,by rw [ll];exact ia l,by rw [rr];exact ib r⟩
    intro j;have sz:=j.isLt
    rw [eq _ (by omega) (by omega),ll,rr,row]

private theorem header {R top m p} (t : Tree) (g : placed R top m p t) :
    128 ≤ p ∧ p+9 ≤ top ∧ (∀ j : Fin 9,m (p+j)=(fields (m (p+4)) (m (p+5)) t)[j.val]!) ∧ ∀ a,weight a t<R := by
  cases t <;> exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1⟩

private theorem cache {R top m p} (t : Tree) (g : placed R top m p t) (axis : Axis) :
    m (p+5+axis.field)=weight axis t := by
  have row:=(header t g).2.2.1
  cases t <;> cases axis <;> first | exact row 6 | exact row 7 | exact row 8

private theorem can_read {R top m p} (t : Tree) (g : placed R top m p t) (space : top ≤ R) : stored R m p t := by
  induction t generalizing p with
  | leaf a=>
    have all:=cache (.leaf a) g
    obtain ⟨lo,bound,row,weights,small,small'⟩:=g
    refine ⟨⟨lo,by omega,fun axis=>⟨all axis,weights axis⟩⟩,row 0,row 4,row 5,small,small'⟩
  | fork a b ia ib=>
    have all:=cache (.fork a b) g
    obtain ⟨lo,bound,row,weights,left,right⟩:=g
    refine ⟨⟨lo,by omega,fun axis=>⟨all axis,weights axis⟩⟩,row 0,?_,ia left,ib right⟩
    intro axis;cases axis <;> first | exact row 1 | exact row 2 | exact row 3

private theorem commit (R top : ℕ) (s : NatState) (exprs : List Expr) (row : List ℕ)
    (dst : s.mem 6=top) (big : 128 ≤ top) (space : top+9<R) (n : exprs.length=9)
    (valid : ∀ e∈exprs,SafeRead top s.mem e ∧ e.small R s.mem)
    (keys : exprs.map (Expr.eval s.mem)=row) :
    ∃ t,BEval R (emitFields 6 0 exprs) s 9 t ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀ j : Fin 9,t.mem (top+j)=row[j.val]!) ∧ ∀ i,i<top ∨ top+9  ≤  i → t.mem i=s.mem i := by
  obtain ⟨d,work,input,output,write⟩:=emit_run R top 6 0 exprs s (by decide) dst big (by simp [n];omega) valid
  have count : row.length=9 := by rw [←keys,List.length_map,n]
  rw [n] at work;simp only [Nat.add_zero,keys] at write
  refine ⟨d,work,input,output,?_,?_⟩
  · intro j;have hp : j.val<row.length := by rw [count];exact j.isLt
    simp [write,extend,hp]
  · intro i hi;rw [write];rcases hi with lo|hi
    · simp [extend,show ¬ top  ≤  i by omega]
    · simp [extend,show top  ≤  i by omega,List.getElem?_eq_none (by omega : row.length ≤ i-top)]

private theorem valid_reg (R top : ℕ) (s : NatState) (i : ℕ) (small : i<64) (big : 128 ≤ top) (value : s.mem i<R) :
    SafeRead top s.mem (reg i) ∧ (reg i).small R s.mem := ⟨by change i<top;omega,by exact ⟨Or.inl small,value⟩⟩
private theorem valid_cell (R top : ℕ) (s : NatState) (r p col val : ℕ) (small : r<64) (dst : s.mem r=p)
    (beginAt : 128 ≤ p) (bound : p+col<top) (cap : top<R) (value : s.mem (p+col)=val) (fit : val<R) :
    (SafeRead top s.mem (cell r col) ∧ (cell r col).small R s.mem) ∧ (cell r col).eval s.mem=val := by
  simp [SafeRead,cell,pointer,Expr.small,Expr.eval,Op.nat,Outside,dst,value];omega

private theorem stats (axis : Axis) (q : ℕ) (u : Payload) (t : Tree) :
    pathNodes axis q t ≤ height t+1 ∧ 0<pathNodes axis q t ∧
    ∀ a,weight a (.leaf (target axis q t)) ≤ weight a t ∧
      weight a (replaceAt axis q u t)=weight a t-weight a (.leaf (target axis q t))+weight a (.leaf u) := by
  induction t generalizing q with
  | leaf x=>simp [pathNodes,height,target,replaceAt,weight]
  | fork a b ia ib=>
    by_cases small : q<weight axis a
    · obtain ⟨len,pos,data⟩:=ia q
      simp only [pathNodes,if_pos small,target,replaceAt,height]
      refine ⟨by omega,by omega,?_⟩
      intro dim;obtain ⟨bound,updated⟩:=data dim
      simp only [weight] at updated bound ⊢
      omega
    · obtain ⟨len,pos,data⟩:=ib (q-weight axis a)
      simp only [pathNodes,if_neg small,target,replaceAt,height]
      refine ⟨by omega,by omega,?_⟩
      intro dim;obtain ⟨bound,updated⟩:=data dim
      simp only [weight] at updated bound ⊢
      omega

private def afterRow (left : Bool) (next l r : ℕ) (a b : Tree) (old u : Payload) : List ℕ :=
  [1,weight .rows a,if left then weight .letters a-old.letters+u.letters else weight .letters a,
   if left then weight .live a-old.live+u.live else weight .live a,
   if left then next else l,if left then r else next,weight .rows a+weight .rows b,
   weight .letters a+weight .letters b-old.letters+u.letters,weight .live a+weight .live b-old.live+u.live]

private theorem leftRow (axis : Axis) (key next r : ℕ) (a b : Tree) (u : Payload) :
    afterRow true next 0 r a b (target axis key a) u=fields next r (.fork (replaceAt axis key u a) b) := by
  have raw:=(stats axis key u a).2.2 .letters
  have live:=(stats axis key u a).2.2 .live
  have cnt:=(stats axis key u a).2.2 .rows
  simp only [weight] at raw live cnt
  simp only [afterRow,fields,↓reduceIte,List.cons.injEq,and_true]
  exact ⟨trivial,by omega,by omega,by omega,trivial,trivial,by omega,by omega,by omega⟩

private theorem rightRow (axis : Axis) (key next l : ℕ) (a b : Tree) (u : Payload) :
    afterRow false next l 0 a b (target axis key b) u=fields l next (.fork a (replaceAt axis key u b)) := by
  have raw:=(stats axis key u b).2.2 .letters
  have live:=(stats axis key u b).2.2 .live
  have cnt:=(stats axis key u b).2.2 .rows
  simp only [weight] at raw live cnt
  simp only [afterRow,fields,Bool.false_eq_true,↓reduceIte,List.cons.injEq,and_true]
  exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,by omega,by omega,by omega⟩

private abbrev GoodExpr (R top : ℕ) (s : NatState) (e : Expr) := SafeRead top s.mem e ∧ e.small R s.mem
private theorem rgood (R top : ℕ) (s : NatState) (raw : Bool) (e : Expr) (old u : Payload)
    (args : arguments s.mem old u) (big : 128 ≤ top)
    (ol : old.letters<R) (oa : old.live<R) (ul : u.letters<R) (ua : u.live<R)
    (good : GoodExpr R top s e) :
    GoodExpr R top s (revised raw e) ∧ (revised raw e).eval s.mem =
      e.eval s.mem-(if raw then old.letters else old.live)+(if raw then u.letters else u.live) := by
  obtain ⟨g7,g8,_,_,g11,g12⟩:=args
  have a:=valid_reg R top s 7 (by decide) big (by omega)
  have b:=valid_reg R top s 8 (by decide) big (by omega)
  have c:=valid_reg R top s 11 (by decide) big (by omega)
  have d:=valid_reg R top s 12 (by decide) big (by omega)
  cases raw
  · exact ⟨⟨⟨⟨good.1,d.1⟩,b.1⟩,⟨good.2,d.2⟩,b.2⟩,by change e.eval s.mem-s.mem 12+s.mem 8=e.eval s.mem-old.live+u.live;rw [g12,g8]⟩
  · exact ⟨⟨⟨⟨good.1,c.1⟩,a.1⟩,⟨good.2,c.2⟩,a.2⟩,by change e.eval s.mem-s.mem 11+s.mem 7=e.eval s.mem-old.letters+u.letters;rw [g11,g7]⟩

private theorem node_store (R top p : ℕ) (s : NatState) (a b : Tree) (old u : Payload) (left : Bool)
    (heap : placed R top s.mem p (.fork a b)) (dst : s.mem 6=top) (src : s.mem 50=p) (space : top+9<R)
    (args : arguments s.mem old u) (ol : old.letters<R) (oa : old.live<R) (ul : u.letters<R) (ua : u.live<R) :
    ∃ t,BEval R (emitFields 6 0 (nodeFields left)) s 9 t ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀ j : Fin 9,t.mem (top+j)=(afterRow left (top+9) (s.mem (p+4)) (s.mem (p+5)) a b old u)[j.val]!) ∧
      ∀ i,i<top ∨ top+9 ≤ i → t.mem i=s.mem i := by
  have base:=header (.fork a b) heap
  have lh:=header a heap.2.2.2.2.1
  have rh:=header b heap.2.2.2.2.2
  have read (k v : ℕ) (off : k ≤ 8) (vfit : v<R) (value : s.mem (p+k)=v) :=
    valid_cell R top s 50 p k v (by decide) src base.1 (by omega) (by omega) value vfit
  have c1:=read 1 _ (by decide) (lh.2.2.2 .rows) (base.2.2.1 1)
  have c2:=read 2 _ (by decide) (lh.2.2.2 .letters) (base.2.2.1 2)
  have c3:=read 3 _ (by decide) (lh.2.2.2 .live) (base.2.2.1 3)
  have c4:=read 4 _ (by decide) (by omega : s.mem (p+4)<R) rfl
  have c5:=read 5 _ (by decide) (by omega : s.mem (p+5)<R) rfl
  have c6:=read 6 _ (by decide) (base.2.2.2 .rows) (base.2.2.1 6)
  have c7:=read 7 _ (by decide) (base.2.2.2 .letters) (base.2.2.1 7)
  have c8:=read 8 _ (by decide) (base.2.2.2 .live) (base.2.2.1 8)
  have rev (raw : Bool) (e : Expr) :=rgood R top s raw e old u args (by omega) ol oa ul ua
  have d2:=rev true _ c2.1
  have d3:=rev false _ c3.1
  have d7:=rev true _ c7.1
  have d8:=rev false _ c8.1
  have g6:=valid_reg R top s 6 (by decide) (by omega) (by omega)
  have fresh : GoodExpr R top s (reg 6+9) := ⟨⟨g6.1,trivial⟩,g6.2,by change 9<R;omega⟩
  have equal : (reg 6+9).eval s.mem=top+9 := by change s.mem 6+9=top+9;rw [dst]
  apply commit R top s _ _ dst (by omega) space (by cases left <;> rfl)
  · intro e mem
    cases left <;> simp only [nodeFields,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at mem
    all_goals rcases mem with h|h|h|h|h|h|h|h|h <;> subst e
    all_goals first | exact ⟨trivial,by change 1<R;omega⟩ | exact c1.1 | exact c2.1 | exact c3.1 | exact c4.1 | exact c5.1 | exact c6.1 | exact d2.1 | exact d3.1 | exact d7.1 | exact d8.1 | exact fresh
  · cases left <;> simp only [nodeFields,afterRow,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
      d2.2,d3.2,d7.2,d8.2,c1.2,c2.2,c3.2,c4.2,c5.2,c6.2,c7.2,c8.2,equal] <;> rfl

private theorem set_val (s : NatState) (regId v R : ℕ) (e : Expr) (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set regId e) s 1 (s.put regId v) := by rw [←eq];exact .set fit

private def Cut (s : NatState) (left : Bool) (v : ℕ) := if left then s else s.put 51 v
private theorem cut_keep (s : NatState) (left : Bool) (v j : ℕ) (ne : j≠51) :
    (Cut s left v).mem j=s.mem j := by cases left <;> simp [Cut,NatState.put,Function.update_of_ne ne]
private theorem cut_key (s : NatState) (left : Bool) (v : ℕ) :
    (Cut s left v).mem 51=if left then s.mem 51 else v := by cases left <;> simp [Cut,NatState.put]

private theorem node_walk (axis : Axis) (R top p q : ℕ) (s : NatState) (a b : Tree) (old u : Payload) (left : Bool)
    (heap : placed R top s.mem p (.fork a b)) (dst : s.mem 6=top) (src : s.mem 50=p) (key : s.mem 51=q)
    (space : top+9<R) (qfit : q<R) (args : arguments s.mem old u)
    (ol : old.letters<R) (oa : old.live<R) (ul : u.letters<R) (ua : u.live<R) :
    ∃ k t,BEval R (walkNode axis left) s k t ∧ k ≤ 12 ∧ unchanged s t top (top+9) ∧
      t.mem 6=top+9 ∧ t.mem 50=(if left then s.mem (p+4) else s.mem (p+5)) ∧
      t.mem 51=(if left then q else q-weight axis a) ∧
      ∀ j : Fin 9,t.mem (top+j)=(afterRow left (top+9) (s.mem (p+4)) (s.mem (p+5)) a b old u)[j.val]! := by
  obtain ⟨mid,build,mi,mo,mrow,mframe⟩:=node_store R top p s a b old u left heap dst src space args ol oa ul ua
  have H:=header (.fork a b) heap
  have L:=header a heap.2.2.2.2.1
  have V:=header b heap.2.2.2.2.2
  have midSrc : mid.mem 50=p := (mframe _ (Or.inl (by omega))).trans src
  have midKey : mid.mem 51=q := (mframe _ (Or.inl (by omega))).trans key
  have df : axis.field ≤ 3 := by cases axis <;> decide
  have leftData : s.mem (p+axis.field)=weight axis a := by cases axis <;> first | exact H.2.2.1 1 | exact H.2.2.1 2 | exact H.2.2.1 3
  have smallAxis := valid_cell R top mid 50 p axis.field (weight axis a) (by decide) midSrc H.1 (by omega) (by omega)
    ((mframe _ (Or.inl (by omega))).trans leftData) (L.2.2.2 axis)
  let v:=Cut mid left (q-weight axis a)
  have cut : BEval R (residualCmd axis left) mid (if left then 0 else 1) v := by
    cases left
    · change BEval R (.set 51 (reg 51-cell 50 axis.field)) mid 1 (mid.put 51 (q-weight axis a))
      refine set_val mid 51 _ R (reg 51-cell 50 axis.field) ⟨by simp [Expr.small,Outside,midKey,qfit],smallAxis.1.2⟩ ?_
      change mid.mem 51-(cell 50 axis.field).eval mid.mem=q-weight axis a;rw [midKey,smallAxis.2]
    · exact .skip _
  have memV (i : ℕ) (ne : i≠51) (before : i<top) : v.mem i=s.mem i :=
    (cut_keep _ _ _ _ ne).trans (mframe _ (Or.inl before))
  let child := if left then s.mem (p+4) else s.mem (p+5)
  let w:=v.put 50 child
  let out:=w.put 6 (top+9)
  have offset : (if left then 4 else 5) ≤ 5 := by cases left <;> decide
  have childVal : v.mem (p+(if left then 4 else 5)) =child := by
    rw [memV _ (by omega) (by omega)];cases left <;> rfl
  have childBound : child<R := by dsimp [child];split <;> omega
  have read:=valid_cell R top v 50 p (if left then 4 else 5) child (by decide)
    ((memV _ (by decide) (by omega)).trans src) H.1 (by omega) (by omega) childVal childBound
  have descent : BEval R (.set 50 (cell 50 (if left then 4 else 5))) v 1 w := set_val _ _ _ _ _ read.1.2 read.2
  have cursor : w.mem 6=top := by
    simp only [w,NatState.put,Function.update_of_ne (by decide : 6≠50)]
    exact (memV _ (by decide) (by omega)).trans dst
  have up : BEval R bump w 1 out := set_val _ _ _ _ _ ⟨by simp [Expr.small,Outside,cursor];omega,by change 9<R;omega⟩
    (by change w.mem 6+9=top+9;rw [cursor])
  have trace : BEval R (walkNode axis left) s (9+((if left then 0 else 1)+(1+1))) out := .seq build (.seq cut (.seq descent up))
  refine ⟨_,out,trace,by cases left <;> decide,⟨?_,?_,?_⟩,by simp [out,NatState.put],by simp [out,w,NatState.put,child],?_,?_⟩
  · cases left <;> exact mi
  · cases left <;> exact mo
  · intro j a1 a2 a3 outside
    simp only [out,w,NatState.put,Function.update_of_ne a1,Function.update_of_ne a2]
    exact (cut_keep _ _ _ _ a3).trans (mframe _ outside)
  · simp only [out,w,NatState.put,Function.update_of_ne (by decide : 51≠6),Function.update_of_ne (by decide : 51≠50)]
    exact (cut_key _ _ _).trans (by rw [midKey])
  · intro j
    have e:=j.isLt
    simp only [out,w,NatState.put,Function.update_of_ne (by omega : top+j.val≠6),Function.update_of_ne (by omega : top+j.val≠50)]
    exact (cut_keep _ _ _ _ (by omega)).trans (mrow j)

private theorem carryArgs {s t : NatState} {x y : Payload} {lo hi : ℕ} (a : arguments s.mem x y)
    (fr : unchanged s t lo hi) (big : 128 ≤ lo) : arguments t.mem x y := by
  obtain ⟨a7,a8,a9,a10,a11,a12⟩:=a
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact (fr.2.2 _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans a7 | exact (fr.2.2 _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans a8 | exact (fr.2.2 _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans a9 | exact (fr.2.2 _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans a10 | exact (fr.2.2 _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans a11 | exact (fr.2.2 _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans a12

private theorem joinFrames {s t d : NatState} {lo mid hi : ℕ} (f : unchanged s t lo mid)
    (g : unchanged t d mid hi) (x : lo ≤ mid) (y : mid ≤ hi) : unchanged s d lo hi := by
  refine ⟨g.1.trans f.1,g.2.1.trans f.2.1,?_⟩
  intro i h k l ext
  exact (g.2.2 _ h k l (by omega)).trans (f.2.2 _ h k l (by omega))

private theorem survive {R lo hi p : ℕ} {s d : NatState} (t : Tree) (fr : unchanged s d lo hi)
    (g : placed R lo s.mem p t) (after : lo ≤ hi) : placed R hi d.mem p t :=
  preserved t g after (fun i big before=>fr.2.2 i (by omega) (by omega) (by omega) (Or.inl before))

private def Segment (R top : ℕ) (s : NatState) (axis : Axis) (q : ℕ) (u : Payload) (t : Tree) :=
  let n:=pathNodes axis q t
  ∃ k mid out,BEval R (copyLoop axis) s k mid ∧ BEval R copyLeaf mid 10 out ∧ k ≤ 14*n ∧
    unchanged s out top (top+9*n) ∧ out.mem 6=top+9*n ∧ placed R (top+9*n) out.mem top (replaceAt axis q u t)

private theorem copy_run (axis : Axis) (u : Payload) (R : ℕ) (t : Tree) (q p top : ℕ) (s : NatState)
    (heap : placed R top s.mem p t) (dst : s.mem 6=top) (src : s.mem 50=p) (key : s.mem 51=q)
    (space : top+9*pathNodes axis q t<R) (qfit : q<R)
    (args : arguments s.mem (target axis q t) u)
    (ul : u.letters<R) (ua : u.live<R) (uf : u.first<R) (us : u.second<R)
    (fits : ∀ x,weight x (replaceAt axis q u t)<R) : Segment R top s axis q u t := by
  induction t generalizing q p s top with
  | leaf x=>
    have H:=header (.leaf x) heap
    change top+9*1<R at space
    have read:=valid_cell R top s 50 p 0 0 (by decide) src H.1 (by omega) (by omega) (H.2.2.1 0) (by omega)
    have stop : BEval R (copyLoop axis) s 1 s := .stop ⟨by change 0<R;omega,read.1.2⟩ (by rw [read.2];rfl)
    obtain ⟨m,exec,io,oo,placedLeaf,frame⟩:=(native_measured_anchor_allocation R top s).2.2.1 u
      (by omega) (by omega) dst args.1 args.2.1 args.2.2.1 args.2.2.2.1 ul ua uf us
    let out:=m.put 6 (top+9)
    have cur : m.mem 6=top := (frame _ (Or.inl (by omega))).trans dst
    have advance : BEval R bump m 1 out := set_val m 6 (top+9) R (reg 6+9)
      ⟨by exact ⟨Or.inl (by decide),by omega⟩,by change 9<R;omega⟩ (by change m.mem 6+9=top+9;rw [cur])
    have leaf : BEval R copyLeaf s 10 out := .seq exec advance
    simp only [Segment,pathNodes,Nat.mul_one,replaceAt]
    refine ⟨1,s,out,stop,leaf,by decide,⟨io,oo,?_⟩,by simp [out,NatState.put],?_⟩
    · intro i ne _ _ h
      simp only [out,NatState.put,Function.update_of_ne ne];exact frame _ h
    · exact preserved _ placedLeaf (by omega) (fun i hi _=>by simp [out,NatState.put,Function.update_of_ne (by omega : i≠6)])
  | fork a b ihL ihR=>
    have H:=header (.fork a b) heap
    have la:=heap.2.2.2.2.1
    have rb:=heap.2.2.2.2.2
    have L:=header a la
    have V:=header b rb
    have npos:=(stats axis q u (.fork a b)).2.1
    have lim : axis.field ≤ 3 := by cases axis <;> decide
    have splitKey : s.mem (p+axis.field)=weight axis a := by cases axis <;> first | exact H.2.2.1 1 | exact H.2.2.1 2 | exact H.2.2.1 3
    have tag:=valid_cell R top s 50 p 0 1 (by decide) src H.1 (by omega) (by omega) (H.2.2.1 0) (by omega)
    have leftVal:=valid_cell R top s 50 p axis.field (weight axis a) (by decide) src H.1 (by omega) (by omega) splitKey (L.2.2.2 axis)
    have loopOk : (Expr.lit 0).small R s.mem ∧ (cell 50 0).small R s.mem := ⟨by change 0<R;omega,tag.1.2⟩
    have loopTrue : (Expr.lit 0).eval s.mem<(cell 50 0).eval s.mem := by rw [tag.2];change 0<1;decide
    have argOk : (reg 51).small R s.mem ∧ (cell 50 axis.field).small R s.mem := ⟨by exact ⟨Or.inl (by decide),by omega⟩,leftVal.1.2⟩
    have testKey : (reg 51).eval s.mem=q := key
    by_cases small : q<weight axis a
    · simp only [target,if_pos small] at args
      simp only [pathNodes,if_pos small] at space
      simp only [replaceAt,if_pos small] at fits
      have oldfit (dim : Axis) :=((stats axis q u a).2.2 dim).1.trans_lt (L.2.2.2 dim)
      have newfit (dim : Axis) : weight dim (replaceAt axis q u a)<R := by
        have h:=fits dim;change _+_<R at h;omega
      obtain ⟨k,w,go,cost,frame,next,child,residual,row⟩:=node_walk axis R top p q s a b
        (target axis q a) u true heap dst src key (by omega) qfit args (oldfit .letters) (oldfit .live) ul ua
      change w.mem 50=s.mem (p+4) at child
      change w.mem 51=q at residual
      have old:=(survive _ frame la (by omega))
      have room : (top+9)+9*pathNodes axis q a<R := by omega
      obtain ⟨j,mid,out,rest,leaf,timed,safe,cursor,built⟩:=ihL q _ (top+9) w old next child residual room (by omega)
        (carryArgs args frame (by omega)) newfit
      have ts : top+9*(1+pathNodes axis q a)=top+9+9*pathNodes axis q a := by omega
      have comb:=joinFrames frame safe (by omega) (by omega)
      have before (j : Fin 9) : out.mem (top+j)=w.mem (top+j) :=
        safe.2.2 _ (by omega) (by omega) (by omega) (Or.inl (by have z:=j.isLt;omega))
      have rowEq : afterRow true (top+9) (s.mem (p+4)) (s.mem (p+5)) a b (target axis q a) u=fields (top+9) (s.mem (p+5)) (.fork (replaceAt axis q u a) b) :=
        leftRow axis q (top+9) (s.mem (p+5)) a b u
      have lt : (reg 51).eval s.mem<(cell 50 axis.field).eval s.mem := by rw [leftVal.2,testKey];exact small
      have pass : BEval R (copyLoop axis) s (1+(1+k)+j) mid := .more loopOk loopTrue (.yes argOk lt go) rest
      rw [rowEq] at row
      have wrote (idx : Fin 9) :=(before idx).trans (row idx)
      have pnew : out.mem (top+4)=top+9 := wrote 4
      have pold : out.mem (top+5)=s.mem (p+5) := wrote 5
      simp only [Segment,pathNodes,if_pos small,replaceAt,ts]
      refine ⟨_,mid,out,pass,leaf,by omega,comb,cursor,by omega,by omega,?_,fits,?_,?_⟩
      · rw [pnew,pold];exact wrote
      · rw [pnew];exact built
      · rw [pold];exact survive _ comb rb (by omega)
    · simp only [target,if_neg small] at args
      simp only [pathNodes,if_neg small] at space
      simp only [replaceAt,if_neg small] at fits
      have oldfit (dim : Axis) :=((stats axis (q-weight axis a) u b).2.2 dim).1.trans_lt (V.2.2.2 dim)
      have newfit (dim : Axis) : weight dim (replaceAt axis (q-weight axis a) u b)<R := by
        have h:=fits dim;change _+_<R at h;omega
      obtain ⟨k,w,go,cost,frame,next,child,residual,row⟩:=node_walk axis R top p q s a b
        (target axis (q-weight axis a) b) u false heap dst src key (by omega) qfit args (oldfit .letters) (oldfit .live) ul ua
      change w.mem 50=s.mem (p+5) at child
      change w.mem 51=(q-weight axis a) at residual
      have old:=(survive _ frame rb (by omega))
      have room : (top+9)+9*pathNodes axis (q-weight axis a) b<R := by omega
      obtain ⟨j,mid,out,rest,leaf,timed,safe,cursor,built⟩:=ihR (q-weight axis a) _ (top+9) w old next child residual room (by omega)
        (carryArgs args frame (by omega)) newfit
      have ts : top+9*(1+pathNodes axis (q-weight axis a) b)=top+9+9*pathNodes axis (q-weight axis a) b := by omega
      have comb:=joinFrames frame safe (by omega) (by omega)
      have before (j : Fin 9) : out.mem (top+j)=w.mem (top+j) :=
        safe.2.2 _ (by omega) (by omega) (by omega) (Or.inl (by have z:=j.isLt;omega))
      have rowEq : afterRow false (top+9) (s.mem (p+4)) (s.mem (p+5)) a b (target axis (q-weight axis a) b) u=fields (s.mem (p+4)) (top+9) (.fork a (replaceAt axis (q-weight axis a) u b)) :=
        rightRow axis (q-weight axis a) (top+9) (s.mem (p+4)) a b u
      have ge : (cell 50 axis.field).eval s.mem ≤ (reg 51).eval s.mem := by rw [leftVal.2,testKey];omega
      have pass : BEval R (copyLoop axis) s (1+(1+k)+j) mid := .more loopOk loopTrue (.no argOk ge go) rest
      rw [rowEq] at row
      have wrote (idx : Fin 9) :=(before idx).trans (row idx)
      have pnew : out.mem (top+5)=top+9 := wrote 5
      have pold : out.mem (top+4)=s.mem (p+4) := wrote 4
      simp only [Segment,pathNodes,if_neg small,replaceAt,ts]
      refine ⟨_,mid,out,pass,leaf,by omega,comb,cursor,by omega,by omega,?_,fits,?_,?_⟩
      · rw [pnew,pold];exact wrote
      · rw [pold];exact survive _ comb la (by omega)
      · rw [pnew];exact built

private theorem gap_aggregates {h : ℕ} {t : FrozenAnchorCoordinates.Node} (g : MeasuredSequence.Good FrozenAnchorCoordinates.operations h t) :
    weight .rows (encode gapPayload t)=t.count ∧ weight .letters (encode gapPayload t)=t.measure.1 ∧ weight .live (encode gapPayload t)=t.measure.2 ∧
    height (encode gapPayload t)≤2*h := by
  induction g with
  | leaf e=>simp [encode,MeasuredSequence.tip,gapPayload,FrozenAnchorCoordinates.operations,weight,height,MeasuredSequence.Tree.count,MeasuredSequence.Tree.measure]
  | @two h a b ga gb ia ib=>
    change _+_=a.count+b.count ∧ _+_=a.measure.1+b.measure.1 ∧ _+_=a.measure.2+b.measure.2 ∧ _
    refine ⟨by rw [ia.1,ib.1],by rw [ia.2.1,ib.2.1],by rw [ia.2.2.1,ib.2.2.1],?_⟩
    change 1+max (height (encode gapPayload a)) (height (encode gapPayload b))≤2*(h+1);omega
  | @three h a b c ga gb gc ia ib ic=>
    change _+(_+_)=a.count+b.count+c.count ∧ _+(_+_)=a.measure.1+b.measure.1+c.measure.1 ∧ _+(_+_)=a.measure.2+b.measure.2+c.measure.2 ∧ _
    refine ⟨by rw [ia.1,ib.1,ic.1,Nat.add_assoc],by rw [ia.2.1,ib.2.1,ic.2.1,Nat.add_assoc],by rw [ia.2.2.1,ib.2.2.1,ic.2.2.1,Nat.add_assoc],?_⟩
    change 1+max (height (encode gapPayload a)) (1+max (height (encode gapPayload b)) (height (encode gapPayload c)))≤2*(h+1);omega

private theorem match_target (axis tally : Axis) (q off : ℕ) (t : Tree) :
    (choose axis tally off q t).item=target axis q t := by
  induction t generalizing q off with
  | leaf x=>rfl
  | fork a b ia ib=>simp only [choose,target];split <;> first | exact ia .. | exact ib ..

private theorem fork_shift (ins : Bool) (q : ℕ) (a b : Tree) :
    shiftShape ins q (.fork a b)=if q<weight .letters a then .fork (shiftShape ins q a) b
    else .fork a (shiftShape ins (q-weight .letters a) b) := by
  by_cases left : q<weight .letters a
  · have all : q<weight .letters a+weight .letters b := by omega
    simp [shiftShape,weight,all,replaceAt,target,left]
  · have cross : q<weight .letters a+weight .letters b ↔ q-weight .letters a<weight .letters b := by omega
    simp only [shiftShape,weight,if_neg left,replaceAt,target,cross]
    split <;> simp_all only

private theorem fork_retire (q : ℕ) (a b : Tree) :
    retireShape q (.fork a b)=if q<weight .rows a then .fork (retireShape q a) b
    else .fork a (retireShape (q-weight .rows a) b) := by
  simp only [retireShape,target,replaceAt];split <;> rfl

private theorem shifts_real {h : ℕ} {t : FrozenAnchorCoordinates.Node} (g : MeasuredSequence.Good FrozenAnchorCoordinates.operations h t)
    (ins : Bool) (q : ℕ) :
    shiftShape ins q (encode gapPayload t)=encode gapPayload (FrozenAnchorCoordinates.shiftTree ins q t).1 := by
  induction g generalizing q with
  | leaf e=>
    cases e with | mk d alive=>
      by_cases cross : q<d
      · cases ins <;> simp [MeasuredSequence.tip,encode,gapPayload,shiftShape,weight,replaceAt,target,shiftedItem,FrozenAnchorCoordinates.shiftTree,FrozenAnchorCoordinates.shiftGap,cross]
      · simp [MeasuredSequence.tip,encode,gapPayload,shiftShape,weight,FrozenAnchorCoordinates.shiftTree,cross]
  | @two h a b ga gb ia ib=>
    have wa:=gap_aggregates ga
    simp only [MeasuredSequence.pair,encode,fork_shift,FrozenAnchorCoordinates.shiftTree,wa.2.1]
    split <;> first | rw [ia];rfl | rw [ib];rfl
  | @three h a b c ga gb gc ia ib ic=>
    have wa:=gap_aggregates ga
    have wb:=gap_aggregates gb
    simp only [MeasuredSequence.triple,encode,fork_shift,FrozenAnchorCoordinates.shiftTree,wa.2.1,wb.2.1]
    by_cases small : q<a.measure.1
    · simp [small,ia,encode]
    · have cross : q-a.measure.1<b.measure.1 ↔ q<a.measure.1+b.measure.1 := by omega
      simp only [if_neg small,cross]
      split
      · rw [ib];rfl
      · rw [Nat.sub_sub,ic];rfl

private theorem retirement_real {h : ℕ} {t : FrozenAnchorCoordinates.Node} (g : MeasuredSequence.Good FrozenAnchorCoordinates.operations h t)
    (q : ℕ) :
    retireShape q (encode gapPayload t)=encode gapPayload (FrozenAnchorDirectory.clearTree q t).1 := by
  induction g generalizing q with
  | leaf e=>rfl
  | @two h a b ga gb ia ib=>
    have wa:=gap_aggregates ga
    simp only [MeasuredSequence.pair,encode,fork_retire,FrozenAnchorDirectory.clearTree,wa.1]
    split <;> first | rw [ia];rfl | rw [ib];rfl
  | @three h a b c ga gb gc ia ib ic=>
    have wa:=gap_aggregates ga
    have wb:=gap_aggregates gb
    simp only [MeasuredSequence.triple,encode,fork_retire,FrozenAnchorDirectory.clearTree,wa.1,wb.1]
    by_cases small : q<a.count
    · simp [small,ia,encode]
    · have cross : q-a.count<b.count ↔ q<a.count+b.count := by omega
      simp only [if_neg small,cross]
      split
      · rw [ib];rfl
      · rw [Nat.sub_sub,ic];rfl

private theorem enough (axis : Axis) : (copyCmd axis).room := by
  cases axis <;> unfold copyCmd copyLoop walkNode copyLeaf residualCmd bump leafCmd nodeFields revised leafFields <;>
    dsimp [emitFields,Cmd.room,pointer,cell,Expr.need,Axis.field]
  all_goals (repeat' apply And.intro) <;> decide

private theorem execute_copy (axis : Axis) (R top p q : ℕ) (s : NatState) (x : Payload) (t : Tree) (rdy : Ready R top p q s axis x t) :
    Copied R top q s axis x t := by
  obtain ⟨heap,dst,src,key,space,qfit,args,ul,ua,uf,us,fits⟩:=rdy
  obtain ⟨n,m,d,first,last,time,frame,cursor,tree⟩:=copy_run axis x R t q p top s heap dst src key space qfit args ul ua uf us fits
  exact ⟨_,d,.seq first last,by omega,frame,cursor,tree⟩

private theorem native_copy (axis : Axis) (σ w top p q : ℕ) (s : NatState) (x : Payload) (t : Tree)
    (rdy : Ready (cap σ) top p q s axis x t) (wide : 8*((copyCmd axis).degree+1)*Nat.clog 2 (σ+3) ≤ w)
    (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w) (entry : c.pc=pc) (code : At P pc ((copyCmd axis).emit.code pc))
    (start : Matches s (view c)) :
    let finish:=top+9*pathNodes axis q t
    ∃ steps,steps ≤ ((copyCmd axis).emit.size+2)*(14*(height t+1)+10) ∧ let out:=run P ω c steps
      out.pc=pc+(copyCmd axis).emit.size ∧ (out.mem 6).toNat=finish ∧
      placed (cap σ) finish (fun j=>(out.mem j).toNat) top (replaceAt axis q x t) ∧
      out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → j≠6 → j≠50 → j≠51 → (j<top ∨ finish ≤ j) → out.mem j=c.mem j) ∧
      (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos := by
  obtain ⟨n,d,work,cost,frame,cursor,tree⟩:=execute_copy axis (cap σ) top p q s x t rdy
  obtain ⟨steps,time,finish,matched,progress,coins⟩:=native_command_link _ (enough axis) σ w wide s d n work P ω pc c entry code start
  have bound:=(stats axis q x t).1
  refine ⟨steps,time.trans (Nat.mul_le_mul_left _ (by omega)),finish,(matched.mem 6 (Or.inl (by decide))).trans cursor,?_,
    matched.input.trans (frame.1.trans start.input.symm),matched.output.trans (frame.2.1.trans start.output.symm),?_,fun i hi=>(progress i hi).2.2,fun i hi=>(coins i hi).1⟩
  · exact preserved _ tree (by omega) (fun j hi _=>matched.mem j (Or.inr hi))
  · intro j ext h k l outside;apply BitVec.eq_of_toNat_eq
    exact (matched.mem j ext).trans ((frame.2.2 j h k l outside).trans (start.mem j ext).symm)

theorem solution (axis : Axis) :
    (copyCmd axis).room ∧
    (∀ (t : Tree) (q : ℕ),pathNodes axis q t ≤ height t+1 ∧ ∀ tally off,(choose axis tally off q t).item=target axis q t) ∧
    (∀ (R top p q : ℕ) (s : NatState) (x : Payload) (t : Tree),Ready R top p q s axis x t → Copied R top q s axis x t) ∧
    (∀ (σ w top p q : ℕ) (s : NatState) (x : Payload) (t : Tree),Ready (cap σ) top p q s axis x t →
      8*((copyCmd axis).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((copyCmd axis).emit.code pc) → Matches s (view c) →
        let finish:=top+9*pathNodes axis q t
        ∃ steps,steps ≤ ((copyCmd axis).emit.size+2)*(14*(height t+1)+10) ∧ let out:=run P ω c steps
          out.pc=pc+(copyCmd axis).emit.size ∧ (out.mem 6).toNat=finish ∧
          placed (cap σ) finish (fun j=>(out.mem j).toNat) top (replaceAt axis q x t) ∧
          out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → j≠6 → j≠50 → j≠51 → (j<top ∨ finish ≤ j) → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ (h : ℕ) (t : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations h t →
      height (encode gapPayload t) ≤ 2*h ∧
      (∀ ins q,shiftShape ins q (encode gapPayload t)=encode gapPayload (FrozenAnchorCoordinates.shiftTree ins q t).1) ∧
      ∀ q,retireShape q (encode gapPayload t)=encode gapPayload (FrozenAnchorDirectory.clearTree q t).1 := by
  refine ⟨enough axis,fun t q=>⟨(stats axis q default t).1,fun tally off=>match_target axis tally q off t⟩,
    execute_copy axis,native_copy axis,?_⟩
  intro h t g;exact ⟨(gap_aggregates g).2.2.2,shifts_real g,retirement_real g⟩
