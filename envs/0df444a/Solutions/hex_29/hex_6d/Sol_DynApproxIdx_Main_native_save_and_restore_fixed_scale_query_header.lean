-- Prove2me | solution 1 for DynApproxIdx.Main.native_save_and_restore_fixed_scale_query_header
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:24:07.620284+00:00
-- url     : https://prove2.me/submissions/cea03245-3761-4c5e-9218-d5e38d236c37

import Definitions.hex_7d.hex_93.Def_DynApproxIdx_Main_NativeQueryInputHeader

open DynApproxIdx.Main DynApproxIdx.Main.NativeQueryInputHeader DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header setAll)

private theorem storeKnown {R dst src x : ℕ} (u : NatState) (low : 128 ≤ dst) (dstFit : dst< R) (regFit : src<64)
    (valFit : x< R) (slot : u.mem src=x) :
    BEval R (.store (.lit dst) (reg src)) u 1 (u.put dst x) := by
  have eq : (reg src).eval u.mem=x := slot
  rw [←eq]
  exact .store dstFit (Or.inr low) ⟨Or.inl regFit,slot.symm ▸ valFit⟩
private theorem loadKnown {R dst src x : ℕ} (u : NatState) (low : 128 ≤ src) (srcFit : src< R)
    (valFit : x< R) (slot : u.mem src=x) :
    BEval R (.set dst (.load (.lit src))) u 1 (u.put dst x) := by
  have eq : (Expr.load (.lit src)).eval u.mem=x := slot
  rw [←eq]
  exact .set ⟨srcFit,Or.inr low,slot.symm ▸ valFit⟩
private theorem keep (u : NatState) (p v j : ℕ) (off : j≠p) : (u.put p v).mem j=u.mem j := by
  simp [NatState.put,Function.update_of_ne off]

theorem solution : NativeQueryInputHeader.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R m tag s large mFit tFit length current
    let u:=s.put lengthCell m
    let d:=u.put tagCell tag
    have readTag : u.mem 4=tag := (keep _ _ _ _ (by decide)).trans current
    have a := storeKnown (R:=R) s (by decide : 128 ≤ lengthCell) (by change 155< R;omega) (by decide) mFit length
    have b := storeKnown (R:=R) u (by decide : 128 ≤ tagCell) (by change 156< R;omega) (by decide) tFit readTag
    exact ⟨d,.seq a b,(keep _ _ _ _ (by decide)).trans (by simp [u,NatState.put]),
      by simp [d,NatState.put],rfl,rfl,fun _ no1 no2=>(keep _ _ _ _ no2).trans (keep _ _ _ _ no1)⟩
  · intro R m tag n k s large mFit tFit nFit kFit len tagAt text threshold
    let u:=s.put 0 m
    let v:=u.put 4 tag
    let w:=v.put 5 n
    let d:=w.put 6 k
    have ua : u.mem tagCell=tag := (keep _ _ _ _ (by decide)).trans tagAt
    have vb : v.mem (header+3)=n :=
      (keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by decide)).trans text)
    have wc : w.mem header=k :=
      (keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by decide)).trans threshold))
    have a : BEval R (.set 0 (.load (.lit lengthCell))) s 1 u :=
      loadKnown _ (by decide) (by change 155< R;omega) mFit len
    have b : BEval R (.set 4 (.load (.lit tagCell))) u 1 v :=
      loadKnown _ (by decide) (by change 156< R;omega) tFit ua
    have e : BEval R (.set 5 (.load (.lit (header+3)))) v 1 w :=
      loadKnown _ (by decide) (by change 131< R;omega) nFit vb
    have f : BEval R (.set 6 (.load (.lit header))) w 1 d :=
      loadKnown _ (by decide) (by change 128< R;omega) kFit wc
    refine ⟨d,.seq a (.seq b (.seq e (.seq f (.skip _)))),by simp [d,w,v,u,NatState.put],
      by simp [d,w,v,NatState.put],by simp [d,w,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
    intro j guard
    have h : j≠0 ∧ j≠4 ∧ j≠5 ∧ j≠6 := by simpa using guard
    exact (keep _ _ _ _ h.2.2.2).trans ((keep _ _ _ _ h.2.2.1).trans ((keep _ _ _ _ h.2.1).trans (keep _ _ _ _ h.1)))
  · dsimp [save,Cmd.room,Expr.need]
    decide
  · dsimp [restore,setAll,Cmd.room,Expr.need]
    decide
