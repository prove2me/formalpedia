-- Prove2me | solution 1 for DynApproxIdx.Main.native_bind_measured_query_base
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:02:53.824121+00:00
-- url     : https://prove2.me/submissions/9a0c8598-d47d-47ff-b0af-070becf837c9

import Definitions.hex_2a.hex_46.Def_DynApproxIdx_Main_NativeBindMeasuredQueryBase
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeBindMeasuredQueryBase DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.FixedScaleController (header setAll)
open DynApproxIdx.Main.FixedScaleQueryArena
open DynApproxIdx.Main.NativeBindQueryIngress (named zeroSide height)
open DynApproxIdx.Main.SignatureArena (pointer cell)
set_option maxHeartbeats 3200000

private abbrev Assignment := ℕ×Expr×ℕ
private def evaluate (seq : List Assignment) (s : NatState) : NatState :=
  seq.foldl (fun u x=>u.put x.1 x.2.2) s
private def verified (R : ℕ) : List Assignment→NatState→Prop
  | [],_ => True
  | (r,e,v)::xs,s => e.eval s.mem=v ∧ e.small R s.mem ∧ verified R xs (s.put r v)
private theorem exec {R} (xs : List Assignment) (s : NatState) (ok : verified R xs s) :
    BEval R (setAll (xs.map (fun x=>(x.1,x.2.1)))) s xs.length (evaluate xs s) := by
  induction xs generalizing s with
  | nil => exact .skip _
  | cons x xs ih =>
    obtain ⟨eq,small,tail⟩:=ok
    have fst : BEval R (.set x.1 x.2.1) s 1 (s.put x.1 x.2.2) := by rw [←eq];exact .set small
    change BEval R (.seq (.set x.1 x.2.1) (setAll (xs.map (fun x=>(x.1,x.2.1))))) s (xs.length+1) (evaluate xs (s.put x.1 x.2.2))
    rw [Nat.add_comm]
    exact .seq fst (ih _ tail)
private theorem unassigned {j} (xs : List Assignment) (s : NatState) (no : j∉xs.map Prod.fst) :
    (evaluate xs s).mem j=s.mem j := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have h : j≠x.1 ∧ j∉xs.map Prod.fst := by simpa only [List.map_cons,List.mem_cons,not_or] using no
    change (evaluate xs (s.put x.1 x.2.2)).mem j=s.mem j
    rw [ih _ h.2]
    simp [NatState.put,Function.update_of_ne h.1]


private def product (U H m dict : ℕ) : List Assignment :=
  values.zip [dict,U,height H,limit U H,named U H,m,named U H+6*m,zeroSide U H,companion U H .runs,
    jobs U H,directory U H,widthPlane U H,sourceA U H,sourceA U H+U] |>.map
      (fun z=>(z.1.1,z.1.2,z.2))
private theorem registerFrame {i : ℕ} (big : 128 ≤ i) : i∉regs := by
  simp [regs,values];omega

theorem solution : NativeBindMeasuredQueryBase.Spec := by
  constructor
  · intro R U H m dict s large size fit df f frameAt dictAt unitAt depAt mAt
    have unit : U ≤ limit U H := by unfold limit;omega
    have hbound : H ≤ limit U H := by
      have bound : H ≤ NativePermanentEditLayout.start U H := by
        unfold NativePermanentEditLayout.start
        exact (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
      unfold limit NativePermanentEditLayout.inverse
      omega
    have fFloor : 128 ≤ f := by dsimp [f,frame];omega
    have fRoom : f+32<R := by dsimp [f,frame];omega
    have limitFit : limit U H < R := by omega
    have frameDiv : f/80=limit U H := by dsimp [f,frame];simp
    have frameDivNat : f.div 80=limit U H := frameDiv
    have codeFit : verified R (product U H m dict) s := by
      change s.mem 155=m at mAt
      simp only [product,values,verified,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,
        NatState.put,Function.update,Expr.eval,Expr.small,Op.nat,Outside]
      have divExpr : (reg 63/80 : Expr)=.bin .div (reg 63) 80 := rfl
      simp only [divExpr,Expr.eval,Expr.small,Op.nat]
      have no26 : f+26≠50 := by omega
      have no28 : f+28≠50 ∧ f+28≠22 := by omega
      norm_num [frameAt,dictAt,unitAt,depAt,mAt,frameDiv,frameDivNat,Outside,height,zeroSide,named,companion,jobs,directory,widthPlane,sourceA,
        NativeQueryInputHeader.lengthCell,no26,no28.1,no28.2]
      all_goals omega
    let a:=evaluate (product U H m dict) s
    have body : BEval R (setAll values) s 14 a := exec _ _ codeFit
    have aFrame (i : ℕ) (off : i∉regs) : a.mem i=s.mem i := unassigned _ _ (by simpa [product,regs,values] using off)
    have aF : a.mem 63=f := (aFrame 63 (by decide)).trans frameAt
    have aInput : a.input=s.input := rfl
    have aOutput : a.output=s.output := rfl
    have firstWords : first.map a.mem=[zeroSide U H,companion U H .runs,height H,jobs U H] := by
      simp [first,a,evaluate,product,values,NatState.put]
    have nextWords : next.map a.mem=[directory U H,named U H+6*m,widthPlane U H,sourceA U H,sourceA U H+U] := by
      simp [next,a,evaluate,product,values,NatState.put]
    obtain ⟨b,putFirst,gotFirst,bF,bIn,bOut,bFrame⟩:=native_save_and_restore_errata_call_frame.1
      R f 0 first a fFloor (by simp [first];omega) aF (by
        intro i hi
        refine ⟨by simp [first] at hi;omega,?_⟩
        have h : a.mem i∈first.map a.mem := List.mem_map.mpr ⟨i,hi,rfl⟩
        rw [firstWords] at h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with e|e|e|e <;> rw [e] <;> simp only [zeroSide,companion,height,jobs] <;> omega)
    have bNext : next.map b.mem=next.map a.mem := by
      apply List.map_congr_left
      intro i hi
      apply bFrame i
      left
      simp [next] at hi
      omega
    obtain ⟨d,putNext,gotNext,dF,dIn,dOut,dFrame⟩:=native_save_and_restore_errata_call_frame.1
      R f 17 next b fFloor (by simp [next];omega) bF (by
        intro i hi
        refine ⟨by simp [next] at hi;omega,?_⟩
        have h : b.mem i∈next.map b.mem := List.mem_map.mpr ⟨i,hi,rfl⟩
        rw [bNext,nextWords] at h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with e|e|e|e|e <;> rw [e] <;> simp only [directory,named,widthPlane,sourceA] <;> omega)
    have regExact (i : ℕ) (lo : i<64) : d.mem i=a.mem i := by
      rw [dFrame i (.inl (by omega)),bFrame i (.inl (by omega))]
    have run : BEval R program s 23 d := .seq body (.seq putFirst putNext)
    refine ⟨d,run,dF,?_,?_,?_,?_,?_,dIn.trans (bIn.trans aInput),dOut.trans (bOut.trans aOutput),?_⟩
    · rw [regExact 50 (by decide)]
      simp [a,evaluate,product,values,NatState.put]
    · rw [regExact 61 (by decide)]
      simp [a,evaluate,product,values,NatState.put]
    · rw [regExact 59 (by decide)]
      simp [a,evaluate,product,values,NatState.put]
    · rw [firstWords] at gotFirst
      intro i hi
      rw [dFrame _ (.inl (by simp at hi;omega))]
      simpa using gotFirst i hi
    · rwa [bNext,nextWords] at gotNext
    · intro i off apart
      apply (dFrame _ ?_).trans
      · apply (bFrame _ ?_).trans (aFrame _ off)
        simp only [writes,not_or,not_and] at apart
        simp [first]
        omega
      · simp only [writes,not_or,not_and] at apart
        simp [next]
        omega
  · dsimp [program,values,first,next,setAll,NativeErrataCallFrame.save,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
