-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_errata_suffix_row
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:27:08.024034+00:00
-- url     : https://prove2.me/submissions/572cb103-8f30-49ec-8ce3-cf3199740cf6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_bf.hex_70.Def_DynApproxIdx_Main_NativeErrataSuffixRows
import Theorems.hex_e8.hex_1e.Thm_DynApproxIdx_Main_native_construct_errata_catalog_entry
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSuffixRows DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (prepare prepared rowAt vectorAt Layout makeEntry)
open DynApproxIdx.Main.NativeErrataPayload (Form pieces tasks material)
open DynApproxIdx.Main.NativeCatalogSliceBatch (Task capacity Live result)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data window extent spell)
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

private theorem outStats {back R dst n s} (ts : List Task)
    (all : ∀ t∈ts, Live back R dst n s t) :
    (result back ts).length ≤ capacity ts ∧
    ∀ x∈result back ts,NativeAnchorKeyCompare.endpoint back x.doc.word.length x.start x.size := by
  induction ts with
  | nil => exact ⟨by simp [result,capacity],by simp [result]⟩
  | cons t ts ih =>
    have here:=all t (List.mem_cons_self ..)
    have use:=native_materialize_catalog_slice_window.1 back t.slices t.lo t.hi here.ends.1
      (fun x mem=>(here.slices x mem).1)
    have rest:=ih (fun u mem=>all u (List.mem_cons_of_mem _ mem))
    change (window back t.slices t.lo t.hi++result back ts).length ≤ t.slices.length+capacity ts ∧ _
    refine ⟨by rw [List.length_append];exact Nat.add_le_add use.2.1 rest.1,?_⟩
    intro x h
    change x∈window back t.slices t.lo t.hi++result back ts at h
    rcases List.mem_append.mp h with l | r
    · exact use.2.2 x l
    · exact rest.2 x r

private theorem slotPrep {R rows links vectors stride : ℕ} (i : ℕ) (s : NatState)
    (g : Layout R rows links vectors stride s) (ib : i < 3) :
    BEval R (prepare i) s 3 (prepared rows links vectors stride i s) ∧
      ∀ j,j≠10 → j≠14 → j≠16 → (prepared rows links vectors stride i s).mem j=s.mem j := by
  obtain ⟨r,l,v,w⟩:=g.registers
  obtain ⟨rh,lh,vh,sh⟩:=g.high
  let a:=s.put 14 (rowAt rows i)
  let b:=a.put 16 (links+i)
  let d:=b.put 10 (vectorAt vectors stride i)
  have first : BEval R (.set 14 (reg 41+Expr.lit (4*i))) s 1 a :=
    putValue (addVal (regVal s 41 rows (by decide) r (by omega)) (literal s (by omega : 4*i < R)))
  have second : BEval R (.set 16 (reg 42+Expr.lit i)) a 1 b :=
    putValue (addVal (regVal a 42 links (by decide) l (by omega)) (literal a (by omega : i < R)))
  have multiple : val R b (reg 44*Expr.lit i) (stride*i) := by
    refine ⟨?_,(regVal b 44 stride (by decide) w sh).2,by change i < R;omega⟩
    change b.mem 44*i=_
    rw [show b.mem 44=stride from w]
  have third : BEval R (.set 10 (reg 43+reg 44*Expr.lit i)) b 1 d :=
    putValue (addVal (regVal b 43 vectors (by decide) v (by omega)) multiple)
  refine ⟨.seq first (.seq second (.seq third (.skip _))),?_⟩
  intro j u v w
  simp [prepared,NatState.put,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w]


theorem solution : NativeErrataSuffixRows.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro back dh R table rows links vectors stride d ref x s coords allot ready
    let mode:=form dh
    let state:=prepared rows links vectors stride 0 s
    let ps:=tasks back ref x.key d (pieces mode)
    change 6*capacity ps ≤ stride at allot
    have enough := coords.high
    obtain ⟨prep,keep⟩:=slotPrep 0 s coords (by decide)
    obtain ⟨k,u,kb,run,row,link,vec,ip,ot,preserve⟩:=native_construct_errata_catalog_entry.1
      back R table vectors d rows links ref x mode state ready
    let v:=u.put 36 1
    have writeCount : BEval R (.set 36 1) u 1 v := .set (by change 1 < R;omega)
    have full : BEval R (recipe back dh d).program s (3+(k+1)) v := .seq prep (.seq run writeCount)
    have geometry : 6*(material back ref x.key d mode).length ≤ stride :=
      (Nat.mul_le_mul_left 6 (outStats ps (fun t mem=>(ready.build.sources t mem).1)).1).trans allot
    have width : (pieces mode).length=1 := by cases dh <;> rfl
    change k ≤ 18*capacity ps+16*(pieces mode).length+13 at kb
    refine ⟨3+(k+1),v,?_,full,by simp [v,recipe,NatState.put],?_,ip,ot,?_⟩
    · change 3+(k+1) ≤ (18*stride+64)*1+4
      omega
    · intro i f look
      have index : i=0 := by
        have inRange := (List.getElem?_eq_some_iff.mp look).choose
        change i < 1 at inRange
        omega
      subst i
      have select : some mode=some f := look
      cases Option.some.inj select
      let e:=makeEntry back ref x d rows vectors stride 0 mode
      have high (j : ℕ) (h : 128 ≤ j) : v.mem j=u.mem j := by
        simp [v,NatState.put,Function.update_of_ne (by omega : j≠36)]
      obtain ⟨rLo,lLo,vLo⟩:=coords.low
      change (v.mem (links+0)=e.key.descriptor ∧ _ ∧ _) ∧ 6*(material back ref x.key d mode).length ≤ stride
      refine ⟨⟨?_,?_,?_⟩,geometry⟩
      · change v.mem links=rows
        exact (high _ lLo).trans link
      · intro j jb
        change v.mem (rows+j)=(e.descriptor back)[j]!
        exact (high _ (by omega)).trans (row j jb)
      · intro j jb
        change v.mem (vectors+j)=(data e.key.slices)[j]!
        exact (high _ (by omega)).trans (vec j jb)
    · intro j no b l w t
      have neq (p : ℕ) (h : p∈NativeErrataDivergenceEntries.scratch) : j≠p := fun eq=>no (eq ▸ h)
      have under : j∉NativeConstructErrataEntry.scratch := by intro h;exact no (by simp [NativeErrataDivergenceEntries.scratch,h])
      have keepV := keep j (neq 10 (by decide)) (neq 14 (by decide)) (neq 16 (by decide))
      have vecAway : j < vectors ∨ vectors+6*capacity ps ≤ j := by omega
      exact (by simp [v,NatState.put,Function.update_of_ne (neq 36 (by decide))] : v.mem j=u.mem j).trans
        ((preserve j under (by omega) (by omega) (by omega) vecAway).trans keepV)
  · intro back dh ref x d endpoint
    let start:=d+(if dh then 1 else 0)
    have same : material back ref x.key d (form dh)=window back x.key.slices start (x.key.text back).length := by
      cases dh <;> simp [material,tasks,form,pieces,NativeErrataPayload.Piece.task,NativeErrataPayload.Piece.key,
        NativeCatalogSliceTask.task,NativeCatalogSliceTask.Cut.index,NativeCatalogSliceBatch.result,start]
    rw [same]
    by_cases inKey : start ≤ (x.key.text back).length
    · have h:=native_materialize_catalog_slice_window.1 back x.key.slices start (x.key.text back).length inKey endpoint
      change spell back (window back x.key.slices start (spell back x.key.slices).length)=(spell back x.key.slices).drop start
      have exact := h.1
      change spell back (window back x.key.slices start (spell back x.key.slices).length) =
        ((spell back x.key.slices).drop start).take ((spell back x.key.slices).length-start) at exact
      rw [exact,←List.length_drop,List.take_length]
    · have cut : spell back (window back x.key.slices start (x.key.text back).length)=[] := by
        have empty (xs : List NativeCatalogSlice.Slice) (lo hi : ℕ) (e : hi ≤ lo) : window back xs lo hi=[] := by
          induction xs generalizing lo hi with
          | nil => rfl
          | cons z zs ih =>
            rw [window,if_neg (by omega)]
            exact ih _ _ (by omega)
        rw [empty _ _ _ (by omega)]
        rfl
      rw [cut,List.drop_eq_nil_of_le (by omega)]
  · intro back dh d
    have prep : (prepare 0).room := by dsimp [prepare,cmds,Cmd.room,Expr.need];decide
    have close : (Cmd.set 36 1).room := by dsimp [Cmd.room,Expr.need];decide
    exact ⟨prep,native_construct_errata_catalog_entry.2 back (form dh),close⟩
