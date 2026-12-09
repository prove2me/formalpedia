-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_anchor_cursor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:25:53.204806+00:00
-- url     : https://prove2.me/submissions/261c520d-0f55-4816-8439-75266ceebc70

import Definitions.hex_a0.hex_47.Def_DynApproxIdx_Main_AnchorReportBuffer
import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations
import Theorems.hex_c2.hex_34.Thm_DynApproxIdx_Main_native_disjoint_range_table_execution
import Theorems.hex_2a.hex_7c.Thm_DynApproxIdx_Main_native_register_rectangle_witness
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open DynApproxIdx.Main.AnchorReportBuffer
private theorem high (b k a:ℕ):128 ≤ cell b k a:=by unfold cell;omega
private theorem addrHi (f l b j:ℕ):128 ≤ addr f l b j:=by unfold addr;omega
private theorem extract {base bank:ℕ} {t:NatState} (b:t.mem 59=base) (k:t.mem 58=bank) :
    Image base bank (localState base bank t) t:=by
  refine ⟨rfl,rfl,b,k,?_,?_⟩
  · intro j h;simp [localState,show j<128 by omega]
  · intro a ha;simp [localState,Nat.not_lt_of_ge ha]
private theorem liftLayout {base bank:ℕ} {s t:NatState} {pts:Points} {S:Set ℕ}
    (img:Image base bank s t) (rep:Layout s.mem pts S):Layout (localState base bank t).mem pts S:=by
  have field (f l b i:ℕ):(localState base bank t).mem (addr f l b i)=s.mem (addr f l b i):=by
    simp [localState,Nat.not_lt_of_ge (addrHi f l b i),img.heap _ (addrHi ..)]
  have four:(localState base bank t).mem 4=s.mem 4:=img.reg 4 (by decide)
  simpa only [Layout,field,four] using rep
private noncomputable instance decRoom (c:Cmd):Decidable c.room:=by
  induction c <;>simp only [Cmd.room] <;>infer_instance
private theorem pointFit {pts:Points} {σ i:ℕ} (hw:BoundedWords (pointWords pts) σ) (hi:i<pts.length) :
    (point pts i).2.2 ≤ σ:=by
  let p:=pts[i]
  have val:point pts i=p:=by simp [point,List.getElem?_eq_getElem hi,p]
  rw [val];apply hw;exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,List.getElem_mem hi,by simp⟩)
theorem solution (pts:Points) (active:Set ℕ) (rows:List ℕ) (j base bank buf σ:ℕ) (s:NatState)
    (ready:AnchorPlaneOperations.Ready base bank s pts active) (saved:Saved base buf s rows)
    (valid:∀i∈rows,i<pts.length) (length:rows.length ≤ pts.length) (hw:BoundedWords (pointWords pts) σ)
    (bb:base<cap σ) (bk:bank<cap σ) (bf:buf<cap σ) (rb:s.mem 59=base) (rk:s.mem 58=bank) (rf:s.mem 60=buf)
    (cursor:s.mem 62=j) (limit:j ≤ rows.length) :
    ∃ (n:ℕ) (v:NatState),BEval (cap σ) AnchorReportBuffer.next s n v ∧ n ≤ 3 ∧
      v.mem 57=(rows[j]?.map (fun i=>(point pts i).2.2+1)).getD 0 ∧ v.mem 62=min (j+1) rows.length ∧
      v.input=s.input ∧ v.output=s.output ∧ (∀i,i≠57 → i≠62 → v.mem i=s.mem i) ∧
      Saved base buf v rows ∧ AnchorPlaneOperations.Ready base bank v pts active ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(AnchorReportBuffer.next.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (AnchorReportBuffer.next.emit.code pc) →
        Matches s (view st) → ∃ k,k ≤ (AnchorReportBuffer.next.emit.size+2)*n ∧ (run P ω st k).pc=pc+AnchorReportBuffer.next.emit.size ∧
          Matches v (view (run P ω st k)) ∧ (∀i<k,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ k,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  let R:=cap σ
  have large:128<R ∧ σ+1<R:=by
    dsimp [R,cap]
    have low:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8
    have hi:=Nat.pow_le_pow_right (by omega : 0<σ+3) (by decide : 1 ≤ 8)
    simp only [pow_one] at hi;omega
  have size:=hw pts.length (by simp [pointWords])
  have r61:=saved.1
  have cond:(reg 62).small R s.mem ∧ (reg 61).small R s.mem:=⟨⟨Or.inl (by decide),cursor ▸ (by omega)⟩,Or.inl (by decide),r61 ▸ (by omega)⟩
  suffices action:∃ (n:ℕ) (v:NatState),BEval R AnchorReportBuffer.next s n v ∧ n ≤ 3 ∧
      v.mem 57=(rows[j]?.map (fun i=>(point pts i).2.2+1)).getD 0 ∧ v.mem 62=min (j+1) rows.length ∧
      v.input=s.input ∧ v.output=s.output ∧ ∀i,i≠57 → i≠62 → v.mem i=s.mem i by
    obtain ⟨n,v,steps,nt,result,advance,inp,out,keep⟩:=action
    have hkeep (i:ℕ) (hi:128 ≤ i):v.mem i=s.mem i:=keep i (by omega) (by omega)
    have memField (f l b i:ℕ):(localState base bank v).mem (addr f l b i)=(localState base bank s).mem (addr f l b i):=by
      simp only [localState,if_neg (Nat.not_lt_of_ge (addrHi ..)),hkeep _ (high ..)]
    have four:(localState base bank v).mem 4=(localState base bank s).mem 4:=keep 4 (by decide) (by decide)
    have layout:Layout (localState base bank v).mem pts active:=by simpa only [Layout,memField,four] using ready.1
    refine ⟨n,v,steps,nt,result,advance,inp,out,keep,⟨(keep 61 (by decide) (by decide)).trans r61,
      fun i x h=>(hkeep _ (high ..)).trans (saved.2 i x h)⟩,⟨layout,fun i hi=>(hkeep _ (high ..)).trans (ready.2 i hi)⟩,?_⟩
    intro w pc st P ω wide entry code start
    obtain ⟨k,t,pc',state,inside,peak⟩:=native_command_link _ (by decide : AnchorReportBuffer.next.room) σ w wide s v _ steps P ω pc st entry code start
    exact ⟨k,t,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
  by_cases h:j<rows.length
  · let i:=rows[j]
    have haveRow:rows[j]?=some i:=List.getElem?_eq_getElem h
    have iok:=valid i (List.getElem_mem h)
    let val:=(point pts i).2.2
    have valFit:val<R:=by have:=pointFit hw iok;dsimp [val];omega
    let rowPtr:Expr:=(reg 59+128)+.bin .pair (reg 60) (128+reg 62)
    let idPtr:Expr:=(reg 59+128)+.bin .pair (reg 58+1) (128+.load rowPtr)
    have loc:rowPtr.eval s.mem=bufferSlot base buf j:=by simp [rowPtr,bufferSlot,Expr.eval,Op.nat,rb,rf,cursor,cell]
    have locSmall:rowPtr.small R s.mem:=⟨⟨⟨Or.inl (by decide),rb ▸ bb⟩,large.1⟩,⟨⟨Or.inl (by decide),rf ▸ bf⟩,large.1,cond.1⟩⟩
    have readRow:s.mem (rowPtr.eval s.mem)=i:=loc ▸ saved.2 j i haveRow
    have rowSmall:(Expr.load rowPtr).small R s.mem:=⟨locSmall,Or.inr (loc ▸ high ..),readRow ▸ (by omega)⟩
    have readVal:((.load rowPtr):Expr).eval s.mem=i:=readRow
    have locId:idPtr.eval s.mem=identifier base bank i:=by simp [idPtr,identifier,cell,Expr.eval,Op.nat,rb,rk,readRow]
    have smallId:idPtr.small R s.mem:=⟨⟨⟨Or.inl (by decide),rb ▸ bb⟩,large.1⟩,
      ⟨⟨⟨Or.inl (by decide),rk ▸ bk⟩,by change 1<R;omega⟩,large.1,rowSmall⟩⟩
    have data:s.mem (idPtr.eval s.mem)=val:=locId ▸ ready.2 i iok
    have payload:(.load idPtr+1:Expr).eval s.mem=val+1:=by simp [Expr.eval,Op.nat,data]
    let t:=s.put 57 (val+1)
    let v:=t.put 62 (j+1)
    have write:BEval R (.set 57 (.load idPtr+1)) s 1 t:=by
      change BEval _ _ _ _ (s.put 57 (val+1));rw [←payload]
      exact .set ⟨⟨smallId,Or.inr (locId ▸ high ..),data ▸ valFit⟩,by change 1<R;omega⟩
    have c62:t.mem 62=j:=by simpa [t,NatState.put] using cursor
    have step:BEval R (incr 62) t 1 v:=by
      change BEval _ (.set 62 (reg 62+1)) _ _ (t.put 62 (j+1));rw [←c62]
      exact .set ⟨⟨Or.inl (by decide),c62 ▸ (by omega)⟩,by change 1<R;omega⟩
    exact ⟨3,v,.yes cond (by change s.mem 62<s.mem 61;omega) (.seq write step),le_rfl,
      by simp [v,t,NatState.put,haveRow,val],by simp [v,NatState.put,Nat.min_eq_left (by omega : j+1 ≤ rows.length)],
      rfl,rfl,fun x a b=>by simp [v,t,NatState.put,Function.update_of_ne b,Function.update_of_ne a]⟩
  · let v:=s.put 57 0
    exact ⟨2,v,.no cond (by change s.mem 61 ≤ s.mem 62;omega) (.set (by change 0<R;omega)),by decide,
      by simp [v,NatState.put,List.getElem?_eq_none (by omega : rows.length ≤ j)],
      by simp [v,NatState.put,cursor,Nat.min_eq_right (by omega : rows.length ≤ j+1)];omega,
      rfl,rfl,fun x a _=>by simp [v,NatState.put,Function.update_of_ne a]⟩
