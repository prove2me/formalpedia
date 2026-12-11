-- Prove2me | solution 1 for DynApproxIdx.Main.native_copy_query_input_for_late_fallback
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:15:56.132473+00:00
-- url     : https://prove2.me/submissions/c1dd7c49-dc10-45f6-8955-dd921f016575

import Definitions.hex_23.hex_1f.Def_DynApproxIdx_Main_NativeRetainIngressPattern
import Theorems.hex_02.hex_b4.Thm_DynApproxIdx_Main_native_copy_catalog_references

open DynApproxIdx.Main DynApproxIdx.Main.NativeRetainIngressPattern DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleQueryArena (frame limit)
open DynApproxIdx.Main.NativeBindQueryIngress (raw)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩
private theorem putReg {R r v : ℕ} {s : NatState} {e : Expr}
    (small : e.small R s.mem) (val : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←val];exact .set small

theorem solution : NativeRetainIngressPattern.Spec := by
  constructor
  · intro R U H pat s ready
    obtain ⟨uLarge,room,patFit⟩:=ready.region
    obtain ⟨frameAt,uAt,patAt⟩:=ready.fields
    let V:=limit U H
    let f:=frame U H
    have VLarge : U ≤ V := by unfold V limit;omega
    have fEq : f=80*V := rfl
    have fLo : 128 ≤ f := by omega
    have fFit : f+26 < R := by omega
    have fDiv : f/80=V := by rw [fEq,Nat.mul_comm];simp
    have targetEq : V-8*U=stored U H := by unfold V limit stored NativeEnterRejectedMode.pattern;omega
    have rawEq : raw U H=75*V := rfl
    let a:=s.put 8 (raw U H)
    let b:=a.put 9 pat.length
    let c:=b.put 60 (stored U H)
    have plan1 : BEval R (.set 8 source) s 1 a :=
      putReg ⟨by change 75<R;omega,onReg (by decide) (by omega) frameAt,by change 80<R;omega⟩
        (by change 75*(s.mem 63/80)=raw U H;rw [frameAt,←show f=frame U H from rfl,fDiv,rawEq])
    have patA : a.mem NativeQueryInputHeader.lengthCell=pat.length :=
      (updateAway _ _ _ _ (by decide)).trans patAt
    have plan2 : BEval R (.set 9 count) a 1 b := putReg
      ⟨by change 155<R;omega,.inr (by change 128≤155;decide),patA.symm ▸ (by omega : pat.length<R)⟩ patA
    have keepB (i : ℕ) (h₁ : i≠8) (h₂ : i≠9) : b.mem i=s.mem i :=
      (updateAway _ _ _ _ h₂).trans (updateAway _ _ _ _ h₁)
    have frameB : b.mem 63=f := (keepB _ (by decide) (by decide)).trans frameAt
    have uB : b.mem (f+26)=U := (keepB _ (by omega) (by omega)).trans uAt
    have r63 : (reg 63).small R b.mem := onReg (by decide) (by omega) frameB
    have addr : (reg 63+26 : Expr).eval b.mem=f+26 := by change b.mem 63+26=f+26;rw [frameB]
    have contents : (Expr.load (reg 63+26)).eval b.mem=U := by change b.mem ((reg 63+26 : Expr).eval b.mem)=U;rw [addr,uB]
    have useful : (Expr.load (reg 63+26)).small R b.mem := by
      refine ⟨⟨r63,by change 26<R;omega⟩,?_,?_⟩
      · rw [addr];exact .inr (by omega)
      · change (Expr.load (reg 63+26)).eval b.mem<R
        rw [contents];omega
    have plan3 : BEval R (.set 60 target) b 1 c :=
      putReg ⟨⟨r63,by change 80<R;omega⟩,by change 8<R ∧ _;exact ⟨by omega,useful⟩⟩ (by
        change b.mem 63/80-8*(Expr.load (reg 63+26)).eval b.mem=stored U H
        rw [frameB,fDiv,contents,targetEq])
    have memory (i : ℕ) (off₁ : i≠8) (off₂ : i≠9) (off₃ : i≠60) : c.mem i=s.mem i :=
      (updateAway _ _ _ _ off₃).trans (keepB _ off₁ off₂)
    have storedFit : stored U H + pat.length ≤ V := by rw [←targetEq];omega
    have storedLow : 128 ≤ stored U H := by unfold stored NativeEnterRejectedMode.pattern;omega
    have qLo : 128 ≤ raw U H := by rw [rawEq];omega
    have unchanged : NativeNumericFormation.wordsAt c.mem (raw U H) pat := by
      intro i hi
      exact (memory _ (by omega) (by omega) (by omega)).trans (ready.rawWords i hi)
    have p8 : c.mem 8=raw U H :=
      (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _))
    have p9 : c.mem 9=pat.length := (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)
    obtain ⟨d,work,dst,src,_,di,doo,after⟩:=native_copy_catalog_references.1 R (raw U H) (stored U H) pat c qLo storedLow
      (by omega) (by omega) (.inr (by omega)) p8 p9 (updateAt _ _ _) unchanged ready.fits
    have bindEval : BEval R NativeRetainIngressPattern.bind s 3 c := .seq plan1 (.seq plan2 plan3)
    have eval : BEval R program s (3*pat.length+5) d := by
      rw [show 3*pat.length+5=3+(3*pat.length+2) by omega]
      exact .seq bindEval work
    refine ⟨d,eval,dst,src,di,doo,?_⟩
    intro i miss sep
    simp only [regs,List.mem_cons,List.mem_nil_iff,or_false,not_or] at miss
    exact (after _ miss.2.2.2 sep).trans (memory _ miss.1 miss.2.1 miss.2.2.1)
  · refine ⟨?_,native_copy_catalog_references.2⟩
    dsimp [NativeRetainIngressPattern.bind,source,target,count,Cmd.room,Expr.need]
    decide
