-- Prove2me | solution 1 for DynApproxIdx.Main.native_advance_edit_patch_header
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:28:06.915046+00:00
-- url     : https://prove2.me/submissions/ae24c836-3b72-49a0-8bbc-44399469d825

import Definitions.hex_ca.hex_4e.Def_DynApproxIdx_Main_NativeAdvanceEditPatchHeader
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad NativeAdvanceEditPatchHeader
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem copy {R dst src x : ℕ} (s : NatState) (dl:128 ≤ dst) (df:dst<R) (sl:128 ≤ src) (sf:src<R) (fit:x<R)
    (mem:s.mem src=x) : BEval R (move dst src) s 1 (s.put dst x) := by
  have run : BEval R (.store (.lit dst) (loadWord src)) s 1 _ := .store df (.inr dl) ⟨sf,.inr sl,mem.trans_lt fit⟩
  have eval' : (loadWord src).eval s.mem=x := mem
  have eq : (.lit dst : Expr).eval s.mem=dst := rfl
  simpa only [move,eval',eq] using run

private theorem bankValue {R base U phase : ℕ} (s : NatState) (cap:159<R) (ba:base<R) (u:U<R) (ph:phase<R)
    (a:s.mem patchBase=base) (b:s.mem (header+7)=U) (c:s.mem passCell=phase) :
  bankExpr.small R s.mem ∧ bankExpr.eval s.mem=bankBase base U phase := by
  have ua : (loadWord patchBase).small R s.mem := ⟨cap,Or.inr (by change 128 ≤ patchBase;decide),a.trans_lt ba⟩
  have ub : (loadWord (header+7)).small R s.mem := ⟨by change 135<R;omega,Or.inr (by change 128 ≤ 135;decide),b.trans_lt u⟩
  have uc : (loadWord passCell).small R s.mem := ⟨by change 142<R;omega,Or.inr (by change 128 ≤ 142;decide),c.trans_lt ph⟩
  refine ⟨⟨ua,⟨⟨by change 2<R;omega,ub⟩,⟨uc,by change 2<R;omega⟩⟩⟩,?_⟩
  change s.mem patchBase+2*s.mem (header+7)*(s.mem passCell%2)=_
  rw [a,b,c];rfl

theorem solution : NativeAdvanceEditPatchHeader.Spec := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro R rank removed start added s cap rF oF sF aF o1 o2 o3 o4
    let a:=s.put cutCell rank
    let b:=a.put removeCell removed
    let c:=b.put arrayCell start
    let d:=c.put lengthCell added
    have ka (i:ℕ) (nr:i≠cutCell) : a.mem i=s.mem i := putEq _ _ _ _ nr
    have kb (i:ℕ) (nr:i≠removeCell) : b.mem i=a.mem i := putEq _ _ _ _ nr
    have kc (i:ℕ) (nr:i≠arrayCell) : c.mem i=b.mem i := putEq _ _ _ _ nr
    have kd (i:ℕ) (nr:i≠lengthCell) : d.mem i=c.mem i := putEq _ _ _ _ nr
    have run0 : BEval R (move cutCell savedOrigin) s 1 a :=
      copy s (by decide) (by change 145 < R;omega) (by decide) (by change 155 < R;omega) rF o1
    have run1 : BEval R (move removeCell (startField .old+1)) a 1 b :=
      copy a (by decide) (by change 146 < R;omega) (by decide) (by change 152 < R;omega) oF ((ka _ (by decide)).trans o2)
    have run2 : BEval R (move arrayCell (startField .new)) b 1 c :=
      copy b (by decide) (by change 147 < R;omega) (by decide) (by change 153 < R;omega) sF ((kb _ (by decide)).trans ((ka _ (by decide)).trans o3))
    have run3 : BEval R (move lengthCell (startField .new+1)) c 1 d :=
      copy c (by decide) (by change 148 < R;omega) (by decide) (by change 154 < R;omega) aF
        ((kc _ (by decide)).trans ((kb _ (by decide)).trans ((ka _ (by decide)).trans o4)))
    refine ⟨d,.seq run0 (.seq run1 (.seq run2 run3)),?_,?_,?_,by simp [d,NatState.put],rfl,rfl,?_⟩
    · rw [kd _ (by decide),kc _ (by decide),kb _ (by decide)];simp [a,NatState.put]
    · rw [kd _ (by decide),kc _ (by decide)];simp [b,NatState.put]
    · rw [kd _ (by decide)];simp [c,NatState.put]
    · exact fun i w x y z=>(kd i z).trans ((kc i y).trans ((kb i x).trans (ka i w)))
  · intro R base U phase s cap baseFit uFit pFit ba ub ph
    let a:=s.put (limitField .old) (oldEnd base U phase)
    let d:=a.put (limitField .new) (newEnd base U phase)
    have fa (i:ℕ) (nr:i≠limitField .old) : a.mem i=s.mem i := putEq _ _ _ _ nr
    have fd (i:ℕ) (nr:i≠limitField .new) : d.mem i=a.mem i := putEq _ _ _ _ nr
    have slots0 := bankValue s cap baseFit uFit pFit ba ub ph
    have ub' := (fa _ (by decide)).trans ub
    have slots1 := bankValue a cap baseFit uFit pFit ((fa _ (by decide)).trans ba) ub' ((fa _ (by decide)).trans ph)
    have r0 : BEval R (.store (.lit (limitField .old)) (bankExpr+loadWord (header+7))) s 1 a := by
      have eval : (bankExpr+loadWord (header+7) : Expr).eval s.mem=oldEnd base U phase := by
        change bankExpr.eval s.mem+s.mem (header+7)=_
        rw [slots0.2,ub];rfl
      have run : BEval R (.store (.lit (limitField .old)) (bankExpr+loadWord (header+7))) s 1 _ :=
        .store (by change 156 < R;omega) (.inr (by change 128 ≤ limitField .old;decide))
          ⟨slots0.1,by exact ⟨by change 135<R;omega,Or.inr (by change 128 ≤ 135;decide),ub.trans_lt uFit⟩⟩
      have addr : (Expr.lit (limitField .old)).eval s.mem=limitField .old := rfl
      simpa only [eval,addr] using run
    have r1 : BEval R (.store (.lit (limitField .new)) (bankExpr+2*loadWord (header+7))) a 1 d := by
      have eval : (bankExpr+2*loadWord (header+7) : Expr).eval a.mem=newEnd base U phase := by
        change bankExpr.eval a.mem+2*a.mem (header+7)=_
        rw [slots1.2,ub'];rfl
      have run : BEval R (.store (.lit (limitField .new)) (bankExpr+2*loadWord (header+7))) a 1 _ :=
        .store (by change 157 < R;omega) (.inr (by change 128 ≤ limitField .new;decide))
          ⟨slots1.1,by exact ⟨by change 2<R;omega,by exact ⟨by change 135<R;omega,Or.inr (by change 128 ≤ 135;decide),ub'.trans_lt uFit⟩⟩⟩
      have addr : (Expr.lit (limitField .new)).eval a.mem=limitField .new := rfl
      simpa only [eval,addr] using run
    refine ⟨d,.seq r0 r1,?_,by simp [d,NatState.put],rfl,rfl,fun i x y=>(fd i y).trans (fa i x)⟩
    rw [fd _ (by decide)];simp [a,NatState.put]
  · dsimp [NativeAdvanceEditPatchHeader.advance,move,loadWord,Cmd.room,Expr.need,startField,savedOrigin,cutCell,removeCell,arrayCell,lengthCell]
    decide
  · dsimp [selectBank,bankExpr,patchBase,loadWord,Cmd.room,Expr.need,limitField,header,passCell]
    decide
  · intro base U phase left right nextL nextR n m n' m' l r nl nr na ma nb mb
    simp only [oldEnd,newEnd] at *
    refine ⟨by omega,by omega,?_⟩
    have cases : phase%2=0 ∨ phase%2=1 := by omega
    rcases cases with even|odd
    · have h : (phase+1)%2=1 := by omega
      simp [bankBase,even,h] at *
      exact .inl (by omega)
    · have h : (phase+1)%2=0 := by omega
      simp [bankBase,odd,h] at *
      exact .inr (by omega)
