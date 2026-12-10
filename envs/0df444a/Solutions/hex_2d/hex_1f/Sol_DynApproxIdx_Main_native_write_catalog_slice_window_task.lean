-- Prove2me | solution 1 for DynApproxIdx.Main.native_write_catalog_slice_window_task
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:40:02.70146+00:00
-- url     : https://prove2.me/submissions/6bd2ab5f-e0c1-4905-b649-a08ee6332914

import Definitions.hex_d2.hex_83.Def_DynApproxIdx_Main_NativeCatalogSliceTask

open DynApproxIdx.Main DynApproxIdx.Main.NativeCatalogSliceTask DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeCatalogSliceBatch (fields)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2

private theorem taskAddr {R table slot : ℕ} (s : NatState) (regIn : s.mem 8=table)
    (hi : table+4*slot+4 < R) (k : ℕ) (kb : k < 4) :
    val R s (addr slot k) (table+4*slot+k) := by
  refine ⟨?_,(regVal s 8 table (by decide) regIn (by omega)).2,?_⟩
  · change s.mem 8+(4*slot+k)=_
    rw [regIn,Nat.add_assoc]
  · change 4*slot+k < R
    omega

private theorem getMember {back R table slot r depth x s}
    (init : Input back R table slot r depth x s) (k : ℕ) (kb : k < 3) :
    val R s (member r k) (x.words back)[k]! := by
  have ⟨_,rval,_⟩:=init.regs
  have lo:=init.descriptorLo
  have hi:=init.descriptorHi
  have within : k < (x.words back).length := kb
  have physical := init.stored k within
  have fields : (x.words back)[k]! < R := by
    rw [getElem!_pos (x.words back) k within]
    exact init.values _ (List.getElem_mem within)
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem (s.mem r+k)=_
    rw [rval]
    exact physical
  · exact ⟨(regVal s r x.descriptor init.regFit rval (by omega)).2,by change k < R;omega⟩
  · change Outside 64 (s.mem r+k)
    rw [rval]
    exact Or.inr (by omega)
  · change s.mem (s.mem r+k) < R
    rw [rval,physical]
    exact fields

private theorem getCut {back R table slot r depth x s}
    (init : Input back R table slot r depth x s) (which : Cut) :
    val R s (which.expr r) (which.index depth (x.text back).length) := by
  have d:=init.regs.2.2
  have enough:=init.endFit
  cases which with
  | zero => exact ⟨rfl,by change 0 < R;omega⟩
  | depth => exact regVal s 34 depth (by decide) d (by omega)
  | succ =>
    refine ⟨?_,(regVal s 34 depth (by decide) d (by omega)).2,by change 1 < R;omega⟩
    change s.mem 34+1=depth+1
    rw [d]
  | total => exact getMember init 2 (by decide)

private theorem nextState {back R table slot r depth x s}
    (init : Input back R table slot r depth x s) (k : ℕ) (kb : k < 4) (v : ℕ) :
    Input back R table slot r depth x (s.put (table+4*slot+k) v) := by
  have low:=init.tableLo
  have sep:=init.apart
  have rr:=init.regFit
  have unchanged (j : ℕ) (off : j≠table+4*slot+k) : (s.put (table+4*slot+k) v).mem j=s.mem j :=
    by simp [NatState.put,Function.update_of_ne off]
  obtain ⟨a,b,c⟩:=init.regs
  refine ⟨low,init.tableHi,init.descriptorLo,init.descriptorHi,sep,rr,init.endFit,?_,?_,init.values⟩
  · exact ⟨(unchanged 8 (by omega)).trans a,(unchanged r (by omega)).trans b,(unchanged 34 (by omega)).trans c⟩
  · intro j within
    change j < 3 at within
    exact (unchanged _ (by omega)).trans (init.stored j within)

theorem solution : NativeCatalogSliceTask.Physical := by
  constructor
  · intro back R table slot r depth x lo hi s ready
    let p:=table+4*slot
    let a:=s.put p x.vector
    let b:=a.put (p+1) x.slices.length
    let c:=b.put (p+2) (lo.index depth (x.text back).length)
    let d:=c.put (p+3) (hi.index depth (x.text back).length)
    have low:=ready.tableLo
    have nextA : Input back R table slot r depth x a := nextState ready 0 (by decide) x.vector
    have nextB : Input back R table slot r depth x b := nextState nextA 1 (by decide) x.slices.length
    have nextC : Input back R table slot r depth x c := nextState nextB 2 (by decide) (lo.index depth (x.text back).length)
    have first : BEval R (.store (addr slot 0) (member r 0)) s 1 a :=
      storeValue (taskAddr s ready.regs.1 ready.tableHi 0 (by decide)) (getMember ready 0 (by decide)) (by omega)
    have second : BEval R (.store (addr slot 1) (member r 1)) a 1 b :=
      storeValue (taskAddr a nextA.regs.1 ready.tableHi 1 (by decide)) (getMember nextA 1 (by decide)) (by omega)
    have third : BEval R (.store (addr slot 2) (lo.expr r)) b 1 c :=
      storeValue (taskAddr b nextB.regs.1 ready.tableHi 2 (by decide)) (getCut nextB lo) (by omega)
    have fourth : BEval R (.store (addr slot 3) (hi.expr r)) c 1 d :=
      storeValue (taskAddr c nextC.regs.1 ready.tableHi 3 (by decide)) (getCut nextC hi) (by omega)
    refine ⟨d,.seq first (.seq second (.seq third (.seq fourth (.skip _)))),?_,rfl,rfl,?_⟩
    · intro j hj
      change j < 4 at hj
      interval_cases j
      · change d.mem (p+0)=x.vector
        simp [d,c,b,a,NatState.put]
      · change d.mem (p+1)=x.slices.length
        simp [d,c,b,NatState.put]
      · change d.mem (p+2)=lo.index depth (x.text back).length
        simp [d,c,NatState.put]
      · change d.mem (p+3)=hi.index depth (x.text back).length
        simp [d,NatState.put]
    · intro j h
      change j < p ∨ p+4 ≤ j at h
      simp [d,c,b,a,NatState.put,Function.update_of_ne (by omega : j≠p+3),Function.update_of_ne (by omega : j≠p+2),
        Function.update_of_ne (by omega : j≠p+1),Function.update_of_ne (by omega : j≠p)]
  · intro slot r lo hi
    cases lo <;> cases hi <;> dsimp [program,addr,member,Cut.expr,cmds,Cmd.room,Expr.need] <;> decide
