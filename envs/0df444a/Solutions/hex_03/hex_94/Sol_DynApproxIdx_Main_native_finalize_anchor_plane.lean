-- Prove2me | solution 1 for DynApproxIdx.Main.native_finalize_anchor_plane
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:19:31.399763+00:00
-- url     : https://prove2.me/submissions/82152cd1-40bd-43b1-94c5-d1c183ec9483

import Theorems.hex_fc.hex_3b.Thm_DynApproxIdx_Main_native_prepare_range_plane
import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations
import Theorems.hex_c2.hex_34.Thm_DynApproxIdx_Main_native_disjoint_range_table_execution
import Theorems.hex_2a.hex_7c.Thm_DynApproxIdx_Main_native_register_rectangle_witness
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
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
theorem solution :
    ∃ B:ℕ,∀ (pts:Points) (base bank σ w pc:ℕ) (s:NatState) (P:Program)
      (ω:ℕ→BitVec w) (st:Config w),Rows base bank s.mem pts → BoundedWords (pointWords pts) σ →
      base<cap σ → bank<cap σ → s.mem 59=base → s.mem 58=bank →
      (8*((embedCmd prepare).degree+1))*Nat.clog 2 (σ+3) ≤ w →
      st.pc=pc → At P pc ((embedCmd prepare).emit.code pc) → Matches s (view st) →
      ∃ (j:ℕ) (q:NatState),j ≤ B*(pts.length+1)*H pts.length ∧ (run P ω st j).pc=pc+(embedCmd prepare).emit.size ∧
        Matches q (view (run P ω st j)) ∧ AnchorPlaneOperations.Ready base bank q pts {i | i<pts.length} ∧
        q.input=s.input ∧ q.output=s.output ∧ (∀other,other≠bank → ∀a,q.mem (cell base other a)=s.mem (cell base other a)) ∧
        (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧
          usedCells (run P ω st i) ≤ usedCells st+i := by
  obtain ⟨B,h⟩:=native_prepare_range_plane
  refine ⟨B,?_⟩
  intro pts base bank σ w pc s P ω st rows hw bfit kfit b k wide entry code start
  let src:=localState base bank s
  have cols:Columns src.mem pts:=by
    refine ⟨rows.1,?_⟩
    intro i hi
    have read (f:ℕ):src.mem (addr f 0 0 i)=s.mem (column base bank f i):=by simp [src,localState,Nat.not_lt_of_ge (addrHi ..),column]
    obtain ⟨x,y,id,_⟩:=rows.2 i hi
    exact ⟨(read 0).trans x,(read 1).trans y,(read 7).trans id⟩
  obtain ⟨j,v,q,time,exit_,state,img,layout,inp,out,frame,closed,peak⟩:=h pts base bank σ w pc src s P ω st hw cols bfit kfit wide entry code start (extract b k)
  have bystander (other:ℕ) (ne:other≠bank) (a:ℕ):q.mem (cell base other a)=s.mem (cell base other a):=by
    let i:=cell base other a
    have hi:Outside 64 i:=Or.inr (high ..)
    exact (state.mem i hi).symm.trans ((congrArg BitVec.toNat (frame other ne a)).trans (start.mem i hi))
  exact ⟨j,q,time,exit_,state,⟨liftLayout img layout,fun i hi=>(bystander (bank+1) (by omega) (128+i)).trans (rows.2 i hi).2.2.2⟩,
    img.input.trans inp,img.output.trans out,bystander,closed,peak⟩
