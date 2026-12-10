-- Prove2me | solution 1 for DynApproxIdx.Main.native_store_all_errata_symbol_tags
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:50:04.148392+00:00
-- url     : https://prove2.me/submissions/300f2fad-5be7-42a8-bb69-c403bf03180b

import Definitions.hex_3b.hex_71.Def_DynApproxIdx_Main_NativeErrataSymbolTags
import Theorems.hex_f2.hex_7f.Thm_DynApproxIdx_Main_native_store_errata_symbol_tag

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSymbolTags DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data)
open DynApproxIdx.Main.NativeAnchorKeyCompare (Source)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.SignatureArena (Bin placed)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem carryPlaced {B R top : ℕ} {m n : ℕ→ℕ} (t : Bin) (p : ℕ)
    (valid : placed B R top m p t) (keep : ∀j,128 ≤ j → j < top → n j=m j) : placed B R top n p t := by
  induction t generalizing p with
  | tip k id =>
    rcases valid with ⟨lo,hi,values,ok⟩
    refine ⟨lo,hi,?_,ok⟩
    intro i
    rw [keep (p+i) (by omega) (by have := i.isLt;omega),keep (p+5) (by omega) (by omega),keep (p+6) (by omega) (by omega)]
    exact values i
  | fork ar a b ia ib =>
    rcases valid with ⟨lo,hi,values,x,y⟩
    have la:=keep (p+5) (by omega) (by omega)
    have lb:=keep (p+6) (by omega) (by omega)
    refine ⟨lo,hi,?_,?_⟩
    · intro i
      rw [keep (p+i) (by omega) (by have := i.isLt;omega),la,lb]
      exact values i
    · exact ⟨la ▸ ia _ x,lb ▸ ib _ y⟩

private theorem keepSource {R q : ℕ} (x : NativeAnchorKeyCompare.Document) {s d : NatState}
    (old : Source R q x s.mem) (keep : ∀j,128 ≤ j → j < q → d.mem j=s.mem j) : Source R q x d.mem := by
  obtain ⟨rootFit,invLo,invHi,topBound,len,letters,inv,t⟩:=old
  refine ⟨rootFit,invLo,invHi,topBound,len,letters,?_,?_⟩
  · intro j a occurs
    have size : j < x.names.length := (List.getElem?_eq_some_iff.mp occurs).choose
    exact (keep _ (by omega) (by omega)).trans (inv j a occurs)
  · intro nonempty
    obtain ⟨tree,h,sp,place⟩:=t nonempty
    exact ⟨tree,h,sp,carryPlaced tree x.root place (fun j lo hi=>keep j lo (by omega))⟩


private theorem dataLength (xs : List NativeCatalogSlice.Slice) : (data xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [data,NativeCatalogSlice.words] at ih ⊢
    omega

private theorem highOutside {j : ℕ} (hj : 128 ≤ j) : j∉scratch := by
  simp [scratch,NativeErrataSymbolTagStep.scratch,NativeErrataSymbolTag.scratch,NativeCatalogSliceWindow.scratch,
    NativeCatalogSliceHead.scratch]
  omega

private theorem carry {back R q ordered table tmp dest depth height parts keys s d}
    (model : Input back R q ordered table tmp dest depth height parts keys s)
    (keep : Frame tmp dest parts keys.length s d) :
    Input back R q ordered table tmp dest depth height parts keys d := by
  have tLo:=model.tmpLo
  have dLo:=model.destLo
  have qTmp:=model.qTmp
  have qDest:=model.qDest
  have below (j : ℕ) (lo : 128 ≤ j) (hi : j < q) : d.mem j=s.mem j :=
    keep j (highOutside lo) (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨tLo,dLo,model.destHi,model.tmpHi,qTmp,qDest,model.apart,
    (keep 9 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans model.sizeReg,?_⟩
  intro i x h
  obtain ⟨id,bound,ord,table,descriptor,row⟩:=model.rows i x h
  obtain ⟨ordLo,tableLo,_,_,descLo,vecLo⟩:=row.memoryLow
  have vecHi:=row.separate.1
  have heap (j : ℕ) (lo : 128 ≤ j) (hi : j < q) : (d.put 14 i).mem j=(s.put 14 i).mem j := by
    simpa [NatState.put,Function.update_of_ne (by omega : j≠14)] using below j lo hi
  have regs (j : ℕ) (lo : j < 128) (neq : j≠14) (safe : j∉scratch) :
      (d.put 14 i).mem j=(s.put 14 i).mem j := by
    simpa [NatState.put,Function.update_of_ne neq] using keep j safe (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨id,bound,ord,table,descriptor,row.memoryLow,row.pointerFit,row.depthFit,row.tailFit,row.separate,
    (heap _ (by omega) ord).trans row.orderedAt,(heap _ (by omega) table).trans row.entryAt,?_,?_,
    row.extentFit,row.fields,?_,?_⟩
  · intro j hj
    change j < 3 at hj
    exact (heap _ (by omega) (by omega)).trans (row.keyAt j hj)
  · intro j h
    have lengthBound : j < 6*x.slices.length := by simpa only [dataLength] using h
    exact (heap _ (by omega) (by omega)).trans (row.dataAt j h)
  · intro z hz
    obtain ⟨src,ht,letters⟩:=row.documents z hz
    exact ⟨keepSource z.doc src heap,ht,letters⟩
  · obtain ⟨a,b,c,e,f,_⟩:=row.regs
    exact ⟨(regs 8 (by decide) (by decide) (by decide)).trans a,(regs 10 (by decide) (by decide) (by decide)).trans b,
      (regs 11 (by decide) (by decide) (by decide)).trans c,(regs 12 (by decide) (by decide) (by decide)).trans e,
      (regs 13 (by decide) (by decide) (by decide)).trans f,by simp [NatState.put]⟩

private theorem overwriteEq {s : NatState} {r i : ℕ} (eq : s.mem r=i) : s.put r i=s := by
  cases s
  simp only [NatState.put,NatState.mk.injEq,and_true] at *
  apply funext
  intro j
  by_cases same : j=r
  · subst j
    simp [eq]
  · simp [Function.update_of_ne same]

private theorem atNext {xs rest : List Key} (x : Key) (i : ℕ) (tail : xs.drop i=x::rest) :
    xs[i]?=some x := by
  have h:=congrArg (fun z : List Key=>z[0]?) tail
  simpa [List.getElem?_drop] using h

private theorem scan {back R q ordered table tmp dest depth height parts xs} (pending : List Key) (i : ℕ) (s : NatState)
    (model : Input back R q ordered table tmp dest depth height parts xs s)
    (tail : xs.drop i=pending) (left : i+pending.length=xs.length) (cursor : s.mem 14=i)
    (written : ∀k,k < i → s.mem (dest+k)=(values back depth xs)[k]!) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ (15*parts+4*height+22)*pending.length+1 ∧ BEval R (loop back) s cost d ∧
      wordsAt d.mem dest (values back depth xs) ∧ d.mem 14=xs.length ∧ d.input=s.input ∧ d.output=s.output ∧
      Frame tmp dest parts xs.length s d := by
  have destLo:=model.destLo
  have tmpLo:=model.tmpLo
  have dstHi:=model.destHi
  have sep:=model.apart
  have ci : val R s (reg 14) i := regVal s 14 i (by decide) cursor (by omega)
  have size : val R s (reg 9) xs.length := regVal s 9 xs.length (by decide) model.sizeReg (by omega)
  induction pending generalizing i s with
  | nil =>
    have eq : i=xs.length := by simpa using left
    have stop : BEval R (loop back) s 1 s := .stop ⟨ci.2,size.2⟩ (by rw [ci.1,size.1,eq])
    refine ⟨1,s,by simp,stop,?_,cursor.trans eq,rfl,rfl,fun _ _ _ _=>rfl⟩
    intro k h
    exact written k (by simpa [values,eq] using h)
  | cons x rest ih =>
    have lim : i < xs.length := by simp at left;omega
    have rowAt:=atNext x i tail
    obtain ⟨id,bound,_,_,_,row⟩:=model.rows i x rowAt
    rw [overwriteEq cursor] at row
    obtain ⟨a,u,ab,one,tag,ip,ot,preserve⟩:=native_store_errata_symbol_tag.1
      back R q ordered table tmp dest i id depth height x s row
    have at14 : u.mem 14=i :=
      (preserve 14 (by decide) (by omega) (Or.inl (by omega))).trans cursor
    let v:=u.put 14 (i+1)
    have inc : val R u (reg 14+1) (i+1) := by
      refine ⟨?_,(regVal u 14 i (by decide) at14 (by omega)).2,by change 1 < R;omega⟩
      change u.mem 14+1=i+1
      rw [at14]
    have advance : BEval R (incr 14) u 1 v := putValue inc
    have frame (j : ℕ) (no : j∉scratch) (rg : j < tmp ∨ tmp+6*parts ≤ j) (rd : j < dest ∨ dest+xs.length ≤ j) :
        v.mem j=s.mem j := by
      have off : j≠14 := by rintro rfl;exact no (by decide)
      have other : j∉NativeErrataSymbolTagStep.scratch := fun h=>no (Finset.mem_insert_of_mem h)
      simpa [v,NatState.put,Function.update_of_ne off] using preserve j other (by omega) (by omega)
    have core:=carry model frame
    have tailV : xs.drop (i+1)=rest := by rw [←List.tail_drop,tail,List.tail_cons]
    have countV : i+1+rest.length=xs.length := by simp at left;omega
    have prefixV (k : ℕ) (kb : k < i+1) : v.mem (dest+k)=(values back depth xs)[k]! := by
      have get : v.mem (dest+k)=u.mem (dest+k) := by
        simp [v,NatState.put,Function.update_of_ne (by omega : dest+k≠14)]
      rw [get]
      by_cases last : k=i
      · subst k
        have h : (values back depth xs)[i]?=some (NativeErrataSymbolTagStep.tag back depth x) := by
          simp [values,List.getElem?_map,rowAt]
        have ix := (List.getElem?_eq_some_iff.mp h).choose
        exact tag.trans ((getElem!_pos (values back depth xs) i ix).trans (List.getElem?_eq_some_iff.mp h).choose_spec).symm
      · exact (preserve _ (by
          intro h
          exact highOutside (by omega : 128 ≤ dest+k) (Finset.mem_insert_of_mem h)) (by omega) (by omega)).trans
            (written k (by omega))
    have indexV : v.mem 14=i+1 := by simp [v,NatState.put]
    have ciV := regVal (R:=R) v 14 (i+1) (by decide) indexV (by omega)
    have sizeV := regVal (R:=R) v 9 xs.length (by decide) core.sizeReg (by omega)
    obtain ⟨b,d,bb,run,valuesD,doneCount,di,doo,fd⟩:=ih (i+1) v core tailV countV indexV prefixV ciV sizeV
    refine ⟨1+(a+1)+b,d,?_,.more ⟨ci.2,size.2⟩ (by rw [ci.1,size.1];exact lim) (.seq one advance) run,
      valuesD,doneCount,di.trans ip,doo.trans ot,fun z no r m=>(fd z no r m).trans (frame z no r m)⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem solution : NativeErrataSymbolTags.Spec := by
  constructor
  · intro back R q ordered table tmp dest depth height parts xs s ready
    let u:=s.put 14 0
    have dLo:=ready.destLo
    have tLo:=ready.tmpLo
    have hi:=ready.destHi
    have first : BEval R (.set 14 0) s 1 u := .set (by change 0<R;omega)
    have seed : Frame tmp dest parts xs.length s u := by
      intro j no _ _
      have off : j≠14 := by rintro rfl;exact no (by decide)
      simp [u,NatState.put,Function.update_of_ne off]
    obtain ⟨j,d,jb,run,pop,n,ip,ot,keep⟩:=scan xs 0 u (carry ready seed) (by simp) (by simp)
      (by simp [u,NatState.put]) (by intro k h;omega)
    exact ⟨1+j,d,by omega,.seq first run,pop,n,ip,ot,fun k no t z=>(keep k no t z).trans (seed k no t z)⟩
  · intro back
    have seed : (Cmd.set 14 0).room := by dsimp [Cmd.room,Expr.need];decide
    have next : (incr 14).room := by dsimp [incr,Cmd.room,Expr.need];decide
    exact ⟨seed,⟨by decide,by decide⟩,native_store_errata_symbol_tag.2 back,next⟩
