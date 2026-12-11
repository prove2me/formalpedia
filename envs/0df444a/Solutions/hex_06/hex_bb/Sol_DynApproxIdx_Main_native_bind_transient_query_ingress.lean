-- Prove2me | solution 1 for DynApproxIdx.Main.native_bind_transient_query_ingress
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:44:17.763819+00:00
-- url     : https://prove2.me/submissions/4a8c6a7d-39c1-4191-8beb-6d8904207fb1

import Definitions.hex_0e.hex_63.Def_DynApproxIdx_Main_NativeBindQueryIngress
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeBindQueryIngress DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.FixedScaleController (header setAll)
open DynApproxIdx.Main.FixedScaleQueryArena (frame top limit journal)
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

private def expected (U H B p : ℕ) : List Assignment :=
  values.zip [U,H,limit U H,names U H,height H,0,zeroSide U H,raw U H,named U H,frame U H,top U H,journal U H,p,B] |>.map
    (fun z=>(z.1.1,z.1.2,z.2))

private theorem limitEq (U H : ℕ) : limit U H=(113+2*H)*U := by
  unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
  ring

theorem solution : NativeBindQueryIngress.Spec := by
  constructor
  · intro R U H B p s big room bFit pFit uAt hAt dictAt bAt
    have hBounds : H ≤ limit U H := by
      rw [limitEq]
      exact (by omega : H ≤ 113+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
    have uBounds : U ≤ limit U H := by
      rw [limitEq];exact Nat.le_mul_of_pos_left _ (by omega)
    have namesBound : names U H ≤ U := Nat.div_le_self _ _
    have htBound : height H < R := by unfold height;omega
    have limPos : 256 ≤ limit U H := by omega
    let f:=frame U H
    have fLo : 128 ≤ f := by unfold f frame;omega
    have fHi : f+32<R := by unfold f frame;omega
    have topEq : limit U H-U=top U H := by unfold top limit;omega
    have jEq : limit U H-3*U=journal U H := by unfold journal limit;omega
    have rawFit : raw U H <R := by unfold raw;omega
    have namedFit : named U H<R := by unfold named;omega
    have zeroFit : zeroSide U H<R := by unfold zeroSide;omega
    have journalFit : journal U H<R := by omega
    have topFit : top U H<R := by omega
    have uFit : U<R := by omega
    have hFit : H<R := by omega
    have nFit : names U H<R := by omega
    have fits : verified R (expected U H B p) s := by
      change s.mem 135=U at uAt
      change s.mem 133=H at hAt
      change s.mem 137=p at dictAt
      change s.mem 138=B at bAt
      simp only [expected,values,verified,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,
        Expr.small,Expr.eval,Op.nat,NatState.put,show header+5=133 from rfl,show header+7=135 from rfl,
        show header+9=137 from rfl,show header+10=138 from rfl]
      have divExpr : (reg 40/(16*(reg 41+1)) : Expr) = .bin .div (reg 40) (16*(reg 41+1)) := rfl
      have subOne : (reg 42-reg 40 : Expr)=.bin .sub (reg 42) (reg 40) := rfl
      have subTwo : (reg 42-3*reg 40 : Expr)=.bin .sub (reg 42) (3*reg 40) := rfl
      simp only [divExpr,subOne,subTwo,Expr.eval,Expr.small,Op.nat,Function.update,Outside]
      norm_num [uAt,hAt,dictAt,bAt,←limitEq,names,height,raw,named,zeroSide,frame,topEq,jEq]
      have divide : U.div (16*(H+1)) = U/(16*(H+1)) := rfl
      omega
    let a:=evaluate (expected U H B p) s
    have step1 : BEval R (setAll values) s 14 a := exec _ _ fits
    have regExact (i : ℕ) (h : i∈[1,6,16,17,40,41,43,44,45,46,47,50,63]) :
        a.mem i=(if i=1 then B else if i=6 then top U H else if i=16 then raw U H else if i=17 then named U H
          else if i=40 then U else if i=41 then H else if i=43 then names U H else if i=44 then height H
          else if i=45 then 0 else if i=46 then zeroSide U H else if i=47 then journal U H else if i=50 then p else f) := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [a,evaluate,expected,values,NatState.put,f]
    have a1 : a.mem 1=B := by simpa using regExact 1 (by simp)
    have a6 : a.mem 6=top U H := by simpa using regExact 6 (by simp)
    have a16 : a.mem 16=raw U H := by simpa using regExact 16 (by simp)
    have a17 : a.mem 17=named U H := by simpa using regExact 17 (by simp)
    have a40 : a.mem 40=U := by simpa using regExact 40 (by simp)
    have a41 : a.mem 41=H := by simpa using regExact 41 (by simp)
    have a43 : a.mem 43=names U H := by simpa using regExact 43 (by simp)
    have a44 : a.mem 44=height H := by simpa using regExact 44 (by simp)
    have a45 : a.mem 45=0 := by simpa using regExact 45 (by simp)
    have a46 : a.mem 46=zeroSide U H := by simpa using regExact 46 (by simp)
    have a47 : a.mem 47=journal U H := by simpa using regExact 47 (by simp)
    have a50 : a.mem 50=p := by simpa using regExact 50 (by simp)
    have a63 : a.mem 63=f := by simpa using regExact 63 (by simp)
    obtain ⟨b,step2,stored2,bf,bi,bo,heapB⟩:=native_save_and_restore_errata_call_frame.1 R f 0 [17,46]
      a fLo (by simp;omega) a63 (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [a17,a46,namedFit,zeroFit])
    have bJ : b.mem 47=journal U H := (heapB _ (by simp;omega)).trans a47
    obtain ⟨c,step3,stored3,cf,ci,co,heapC⟩:=native_save_and_restore_errata_call_frame.1 R f 16 [47]
      b fLo (by simp;omega) bf (by intro i hi;simp at hi;subst i;simp [bJ,journalFit])
    have cLow (i : ℕ) (hi : i<64) : c.mem i=a.mem i := (heapC _ (by simp;omega)).trans (heapB _ (by simp;omega))
    have cVals : [45,41,40,43,44].map c.mem=[0,H,U,names U H,height H] := by
      simp only [List.map_cons,List.map_nil]
      rw [cLow _ (by decide),cLow _ (by decide),cLow _ (by decide),cLow _ (by decide),cLow _ (by decide),a45,a41,a40,a43,a44]
    obtain ⟨d,step4,stored4,df,di,doo,heapD⟩:=native_save_and_restore_errata_call_frame.1 R f 24 [45,41,40,43,44]
      c fLo (by simp;omega) cf (by
        intro i hi
        have h : i<63 := by simp at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
        rw [cLow i (by omega)]
        simp at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [a45,a41,a40,a43,a44,hFit,uFit,nFit,htBound] <;> omega)
    have readReg (i : ℕ) (hi : i<64) : d.mem i=a.mem i := (heapD _ (by simp;omega)).trans (cLow _ hi)
    have arguments : wordsAt d.mem f [named U H,zeroSide U H] := by
      intro i hi
      have ilt : i<2 := hi
      have equal : [17,46].map a.mem=[named U H,zeroSide U H] := by simp [a17,a46]
      rw [equal] at stored2
      rw [heapD (f+i) (by simp;omega),heapC _ (by simp;omega)]
      exact stored2 i ilt
    have journalCell : d.mem (f+16)=journal U H := by
      have h := stored3 0 (by change 0<1;decide)
      exact (heapD (f+16) (by simp <;> omega)).trans (h.trans bJ)
    have ctr : wordsAt d.mem (f+24) [0,H,U,names U H,height H] := by
      rw [←cVals]
      exact stored4
    refine ⟨d,.seq step1 (.seq step2 (.seq step3 step4)),⟨⟨(readReg _ (by decide)).trans a16,
      (readReg _ (by decide)).trans a17,(readReg _ (by decide)).trans a6,(readReg _ (by decide)).trans a1,
      (readReg _ (by decide)).trans a50⟩,df,arguments,journalCell,ctr⟩,di.trans (ci.trans bi),doo.trans (co.trans bo),?_⟩
    intro i miss keep
    unfold written at keep
    exact (heapD _ (by simp;omega)).trans ((heapC _ (by simp;omega)).trans
      ((heapB _ (by simp;omega)).trans (unassigned _ _ miss)))
  · constructor
    · dsimp [program,values,setAll,NativeErrataCallFrame.save,NativeErrataCallFrame.address,Cmd.room,Expr.need]
      decide
    · intro U H m uGe mGe
      have uBounds : U ≤ limit U H := by unfold limit;omega
      have namesBound : names U H ≤ U := Nat.div_le_self _ _
      have volume : 16*(H+1)*names U H ≤ U := by
        unfold names
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self _ _
      refine ⟨volume,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp only [top,limit,raw,named,frame,FixedScaleQueryArena.sourceA,FixedScaleQueryArena.sourceB,zeroSide] at *
      all_goals omega
