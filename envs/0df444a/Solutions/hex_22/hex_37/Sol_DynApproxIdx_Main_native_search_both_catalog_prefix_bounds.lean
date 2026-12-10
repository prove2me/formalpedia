-- Prove2me | solution 1 for DynApproxIdx.Main.native_search_both_catalog_prefix_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:42:52.018194+00:00
-- url     : https://prove2.me/submissions/090bac6e-aa27-4567-96a9-59b13b8b4ac6

import Definitions.hex_e2.hex_3e.Def_DynApproxIdx_Main_NativeLexPrefixBands
import Theorems.hex_d4.hex_15.Thm_DynApproxIdx_Main_native_catalog_prefix_bisect_oracle
import Theorems.hex_72.hex_e4.Thm_DynApproxIdx_Main_native_binary_search_with_bounded_live_registers

open DynApproxIdx.Main DynApproxIdx.Main.NativeLexPrefixBands DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value put slot)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r<R) (hit : s.mem (g+r)=v) (fit : v<R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r<R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r<64) (eq : s.mem r=v) (fit : v<R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem storeValue {R g} (s : NatState) (j : ℕ) (e : Expr) (x : ℕ) (high : 128 ≤ g) (fit : g+j<R)
    (r6 : s.mem 6=g) (ok : val R s e x) :
    BEval R (put j e) s 1 (s.put (g+j) x) := by
  have loc : (slot j).eval s.mem=g+j := by change s.mem 6+j=g+j;rw [r6]
  have small : (slot j).small R s.mem := ⟨(regVal s 6 g (by decide) r6 (by omega)).2,by change j<R;omega⟩
  have ext : Outside 64 ((slot j).eval s.mem) := by rw [loc];exact Or.inr (by omega)
  change BEval R (.store (slot j) e) s 1 (s.put (g+j) x)
  rw [←loc,←ok.1]
  exact .store small ext ok.2


private theorem initializeRun {R g lo hi : ℕ} (strict : Bool) (s : NatState) (gLow : 128 ≤ g) (room : g+28<R)
    (lohi : lo≤hi) (hiFit : hi<R) (base : s.mem 6=g) (atLo : s.mem (g+20)=lo) (atHi : s.mem (g+21)=hi) :
    BEval R (initBand strict) s 3 (initial strict g lo hi s) := by
  let marker:=if strict then 0 else 1
  let u:=s.put (g+15) marker
  let v:=u.put 60 lo
  have tag : val R s (.lit marker) marker := by
    refine ⟨rfl,?_⟩
    change marker<R
    cases strict <;> simp [marker] <;> omega
  have begin_:=storeValue s 15 _ marker gLow (by omega) base tag
  have gU : u.mem 6=g := by simpa [u,NatState.put,Function.update_of_ne (by omega : 6≠g+15)] using base
  have atU : u.mem (g+20)=lo := by simpa [u,NatState.put,Function.update_of_ne (by omega : g+20≠g+15)] using atLo
  have putLo : BEval R (.set 60 (value 20)) u 1 v :=
    putValue (stored (R:=R) u 20 lo gU gLow (by omega) atU (by omega))
  have gV : v.mem 6=g := gU
  have atVL : v.mem (g+20)=lo := by simpa [v,NatState.put,Function.update_of_ne (by omega : g+20≠60)] using atU
  have atVH : v.mem (g+21)=hi := by
    simpa [v,u,NatState.put,Function.update_of_ne (by omega : g+21≠60),Function.update_of_ne (by omega : g+21≠g+15)] using atHi
  have l:=stored (R:=R) v 20 lo gV gLow (by omega) atVL (by omega)
  have h:=stored (R:=R) v 21 hi gV gLow (by omega) atVH hiFit
  have sub : val R v (value 21-value 20) (hi-lo) := by
    refine ⟨?_,h.2,l.2⟩
    change (value 21).eval v.mem-(value 20).eval v.mem=hi-lo
    rw [h.1,l.1]
  exact .seq begin_ (.seq putLo (.seq (putValue sub) (.skip _)))

private theorem setupFrame (strict : Bool) (g h q lo hi : ℕ) (s : NatState) :
    ∀j,StableAddr g h q j → (initial strict g lo hi s).mem j=s.mem j := by
  intro j hj
  obtain ⟨⟨_,_,⟨left,right,_,_⟩,_,_⟩,mode,_⟩:=hj
  simp [initial,NatState.put,Function.update_of_ne mode,Function.update_of_ne left,Function.update_of_ne right]

private theorem initialMark (strict : Bool) (g lo hi : ℕ) (s : NatState) (gLow : 128 ≤ g) :
    (initial strict g lo hi s).mem (g+15)=(if strict then 0 else 1) := by
  simp [initial,NatState.put,Function.update_of_ne (by omega : g+15≠60),Function.update_of_ne (by omega : g+15≠61)]

theorem solution : NativeLexPrefixBands.Spec := by
  constructor
  · intro back σ g h q left table bound depth n allowance lo hi name inv x ys I s input a b
    have lowLayout:=input.lowerLayout
    have glow:=lowLayout.low
    have room:=input.room
    have maxR : ys.length < cap σ := by have := lowLayout.rightFit;omega
    have two : 2 < cap σ := by omega
    obtain ⟨gS,lS,hS⟩:=input.config s input.core
    let u:=initial false g lo hi s
    have start1 := initializeRun false s glow room input.bounds.1 (input.bounds.2.trans_lt maxR) gS lS hS
    have fu := setupFrame false g h q lo hi s
    have ready1 : I u ∧ u.mem (g+15)=1 := ⟨input.stable s u input.core fu,initialMark false g lo hi s glow⟩
    have lowOracle:=native_catalog_prefix_bisect_oracle.1 back false σ g h q left table bound depth n allowance name inv x ys _ lowLayout
    have safeReg (j : ℕ) (hj : NativeLexPrefixBisect.kept g h q j) : NativeTerminalBisect.untouchedRegister j :=
      hj.2.2.1
    obtain ⟨i,w,runA,costA,_,iw,loW,_,ip,op,fw⟩:=
      native_binary_search_with_bounded_live_registers (cap σ) allowance ys.length lo (hi-lo) _ _ _ _ u
        input.lowerStable safeReg lowOracle ready1 two maxR (by simp [u,initial,NatState.put])
        (by simp [u,initial,NatState.put]) (by have := input.bounds;omega)
    change w.mem 60=a.1 at loW
    change i ≤ 1+(allowance+6)*a.2.length at costA
    obtain ⟨gW,_,_⟩:=input.config w iw.1
    let hold1:=w.put (g+27) a.1
    have loFit : a.1<cap σ := input.lowerSize
    have save := storeValue w 27 (reg 60) a.1 glow (by omega) gW (regVal w 60 a.1 (by decide) loW loFit)
    have ph (j : ℕ) (hj : StableAddr g h q j) : hold1.mem j=w.mem j := Function.update_of_ne hj.2.2 _ _
    have ihold := input.stable w hold1 iw.1 ph
    obtain ⟨gH,lH,hH⟩:=input.config hold1 ihold
    let v:=initial true g lo hi hold1
    have start2 := initializeRun true hold1 glow room input.bounds.1 (input.bounds.2.trans_lt maxR) gH lH hH
    have fv := setupFrame true g h q lo hi hold1
    have keepLo : v.mem (g+27)=a.1 := by
      simp [v,initial,hold1,NatState.put,Function.update_of_ne (by omega : g+27≠g+15),
        Function.update_of_ne (by omega : g+27≠60),Function.update_of_ne (by omega : g+27≠61)]
    have ready2 : I v ∧ v.mem (g+15)=0 ∧ v.mem (g+27)=a.1 :=
      ⟨input.stable hold1 v ihold fv,initialMark true g lo hi hold1 glow,keepLo⟩
    have highOracle:=native_catalog_prefix_bisect_oracle.1 back true σ g h q left table bound depth n allowance name inv x ys _ (input.upperLayout a.1)
    obtain ⟨j,d,runB,costB,_,final,hiD,_,din,dout,fd⟩:=
      native_binary_search_with_bounded_live_registers (cap σ) allowance ys.length lo (hi-lo) _ _ _ _ v
        (input.upperStable a.1) safeReg highOracle ready2 two maxR (by simp [v,initial,NatState.put])
        (by simp [v,initial,NatState.put]) (by have := input.bounds;omega)
    change d.mem 60=b.1 at hiD
    change j ≤ 1+(allowance+6)*b.2.length at costB
    refine ⟨3+(i+(1+(3+j))),d,?_,.seq start1 (.seq runA (.seq save (.seq start2 (.seq runB (.skip _))))),
      final.1,final.2.2,hiD,din.trans ip,dout.trans op,?_⟩
    · rw [Nat.mul_add]
      omega
    · intro p hp
      exact (fd p hp.1).trans ((fv p hp).trans ((ph p hp).trans ((fw p hp.1).trans (fu p hp))))
  · intro back
    have prep (strict : Bool) : (initBand strict).room := by
      dsimp [initBand,cmds,value,NativeRopePrefix.put,slot,Cmd.room,Expr.need]
      decide
    have middle := (native_catalog_prefix_bisect_oracle.2 back).2
    have remember : saveLower.room := by
      dsimp [saveLower,NativeRopePrefix.put,slot,Cmd.room,Expr.need]
      decide
    exact ⟨prep false,middle,remember,prep true,middle,True.intro⟩
