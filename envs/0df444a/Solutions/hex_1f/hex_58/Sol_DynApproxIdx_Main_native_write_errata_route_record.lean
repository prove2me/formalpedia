-- Prove2me | solution 1 for DynApproxIdx.Main.native_write_errata_route_record
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:50:05.528833+00:00
-- url     : https://prove2.me/submissions/60c1fb19-b35c-4121-a849-4a9aae1a3238

import Definitions.hex_53.hex_48.Def_DynApproxIdx_Main_NativeWriteErrataRouteRecord
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeWriteErrataRouteRecord DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataRouteRecord (Record row slots address bind)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩

theorem solution : NativeWriteErrataRouteRecord.Spec := by
  constructor
  · intro R base dir count rank s data floor treeFit dirFit rankFit nodeAt rootAt dirAt frameFit record fields
    let dest:=row dir rank
    let f:=s.mem 63
    have destFit : dest+5<R := by unfold dest row;omega
    have destLow : 128 ≤ dest := by unfold dest row;omega
    let a:=s.put 32 f
    let b:=a.put 63 dest
    have save : BEval R (.set 32 (reg 63)) s 1 a := .set ⟨.inl (by decide),frameFit⟩
    have nodeA : a.mem 8=base+4*rank := (updateAway _ _ _ _ (by decide)).trans nodeAt
    have rootA : a.mem 14=base := (updateAway _ _ _ _ (by decide)).trans rootAt
    have dirA : a.mem 15=dir := (updateAway _ _ _ _ (by decide)).trans dirAt
    have pointer : address.eval a.mem=dest := by
      change a.mem 15+5*((a.mem 8-a.mem 14)/4)=dir+5*rank
      rw [nodeA,rootA,dirA,Nat.add_comm base (4*rank),Nat.add_sub_cancel]
      simp
    have setup : BEval R (.set 63 address) a 1 b := by
      change BEval _ _ _ _ (a.put 63 dest)
      rw [←pointer]
      have prior : (reg 8-reg 14 : Expr).small R a.mem :=
        ⟨onReg (by decide) (by omega) nodeA,onReg (by decide) (by omega) rootA⟩
      have right : (5*((reg 8-reg 14)/4) : Expr).small R a.mem :=
        ⟨by change 5<R;omega,prior,by change 4<R;omega⟩
      exact .set ⟨onReg (by decide) (by omega) dirA,right⟩
    have bHeap (i : ℕ) (a₁ : i≠32) (a₂ : i≠63) : b.mem i=s.mem i :=
      (updateAway _ _ _ _ a₂).trans (updateAway _ _ _ _ a₁)
    have fieldsAt : slots.map b.mem=data.words := by
      conv_rhs => rw [←record]
      apply List.map_congr_left
      intro i hi
      exact bHeap i (by simp [slots] at hi;omega) (by simp [slots] at hi;omega)
    obtain ⟨c,work,values,_,ci,co,heapC⟩:=native_save_and_restore_errata_call_frame.1
      R dest 0 slots b destLow (by simp [slots];omega) (updateAt _ _ _) (by
        intro i hi
        refine ⟨by simp [slots] at hi;omega,?_⟩
        apply fields
        rw [←fieldsAt]
        exact List.mem_map.mpr ⟨i,hi,rfl⟩)
    have fHeld : c.mem 32=f := (heapC _ (.inl (by omega))).trans
      ((updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _))
    let d:=c.put 63 f
    have restore : BEval R (.set 63 (reg 32)) c 1 d := by
      change BEval _ _ _ _ (c.put 63 f)
      rw [←show (reg 32).eval c.mem=f from fHeld]
      exact .set (onReg (by decide) frameFit fHeld)
    have step : BEval R program s 8 d := .seq (.seq save setup) (.seq work restore)
    refine ⟨d,step,?_,updateAt _ _ _,ci,co,?_⟩
    · intro i hi
      exact (updateAway c 63 _ _ (by omega)).trans (by simpa only [Nat.add_zero,fieldsAt] using values i (by simpa [fieldsAt] using hi))
    · intro i off region
      by_cases last : i=63
      · subst i;exact updateAt _ _ _
      · exact (updateAway _ _ _ _ last).trans ((heapC _ (by simpa [slots] using region)).trans (bHeap _ off last))
  · dsimp [program,NativeErrataRouteRecord.bind,NativeErrataRouteRecord.address,slots,NativeErrataCallFrame.save,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
