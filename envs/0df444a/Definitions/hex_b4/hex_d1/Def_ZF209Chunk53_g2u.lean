-- Prove2me | Definitions.hex_b4.hex_d1.Def_ZF209Chunk53_g2u
-- name    : ZF209Chunk53_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:50:38.754036+00:00
-- url     : https://prove2.me/theorems/b4d18299-5f6c-5507-8db5-a2c8bb10455d
-- title:
--   ZF209Chunk53_g2u
-- statement:
--   ZF209Chunk53_g2u is the next chunk of the ZF209 development, importing only the published server chain AesopInit+47r2_g2u+48_g2u+49_g2u+50_g2u+51_g2u+52_g2u+Std. It continues the canonical 53_g2 body with the envelope repointed to the published server modules.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Definitions.hex_23.hex_b4.Def_ZF209Chunk51_g2u
public import Definitions.hex_50.hex_44.Def_ZF209Chunk52_g2u
public import Std

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: ModelNativeGuard (from ProofSources/ModelNativeGuard.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeGuard
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem clearX_terminates (ρ:Nat→M) : ∀x:M,clearX ρ x := by
 apply (clearX_certificate ρ).induction
 · exact nativeReaches_trans (nativeReaches_step (step7_zero ρ 0 0)) (nativeReaches_step (step9 ρ 0 0))
 · intro x ih
   change clearX ρ x at ih
   change clearX ρ (x+1)
   exact nativeReaches_trans (nativeReaches_step (step7_dec ρ 0 x))
    (nativeReaches_trans (nativeReaches_step (step8 ρ 0 x))
    (nativeReaches_trans (nativeReaches_step (step5_zero ρ 0 x)) ih))
theorem clearH_terminates (ρ:Nat→M) : ∀h:M,clearH ρ h := by
 apply (clearH_certificate ρ).induction
 · intro x
   exact nativeReaches_trans (nativeReaches_step (step5_zero ρ 0 x)) (clearX_terminates ρ x)
 · intro h ih
   change clearH ρ h at ih
   change clearH ρ (h+1)
   intro x
   exact nativeReaches_trans (nativeReaches_step (step5_dec ρ h x))
    (nativeReaches_trans (nativeReaches_step (step6 ρ h x)) (ih x))
theorem native_guard (ρ:Nat→M) : ∀h:M,guardResult ρ h := by
 apply (guardResult_certificate ρ).induction
 · change guardResult ρ 0
   intro x
   constructor
   · intro hx; subst x
     exact nativeReaches_trans (nativeReaches_step (step0_zero ρ 0 0)) (nativeReaches_step (step4_zero ρ 0 0))
   · intro hx
     have hp:0<x:=pos_iff_ne_zero.mpr (Ne.symm hx)
     have he:modelPredecessor x+1=x:=modelPredecessor_of_pos x hp
     rw [←he]
     exact nativeReaches_trans (nativeReaches_step (step0_zero ρ 0 _))
      (nativeReaches_trans (nativeReaches_step (step4_dec ρ 0 _)) (clearH_terminates ρ 0 _))
 · intro h ih
   change guardResult ρ h at ih
   change guardResult ρ (h+1)
   intro x
   by_cases hz:x=0
   · subst x
     constructor
     · intro he; exact False.elim ((by simp : h+1≠(0:M)) he)
     · intro _
       exact nativeReaches_trans (nativeReaches_step (step0_dec ρ h 0))
        (nativeReaches_trans (nativeReaches_step (step1_zero ρ h 0))
        (nativeReaches_trans (nativeReaches_step (step3 ρ h 0)) (clearH_terminates ρ h 0)))
   · have hp:0<x:=pos_iff_ne_zero.mpr hz
     have he:modelPredecessor x+1=x:=modelPredecessor_of_pos x hp
     rw [←he]
     have hprefix:=nativeReaches_trans (nativeReaches_step (step0_dec ρ h (modelPredecessor x+1)))
      (nativeReaches_trans (nativeReaches_step (step1_dec ρ h (modelPredecessor x)))
      (nativeReaches_step (step2 ρ h (modelPredecessor x))))
     constructor
     · intro heq
       exact nativeReaches_trans hprefix ((ih _).1 (add_right_cancel heq))
     · intro hne
       exact nativeReaches_trans hprefix ((ih _).2 (by intro e;exact hne (congrArg (fun z:M=>z+1) e)))
lemma native_guard_equal (ρ:Nat→M) (h x:M) (he:h=x) :
 nativeReaches (guardState ρ 0 h x) (guardState ρ 10 0 0) := (native_guard ρ h x).1 he
lemma native_guard_unequal (ρ:Nat→M) (h x:M) (he:h≠x) :
 nativeReaches (guardState ρ 0 h x) (guardState ρ 11 0 0) := (native_guard ρ h x).2 he
end ZF209.NativeGuard
end

section
/-! unit: ModelNativeUnpairLoop (from ProofSources/ModelNativeUnpairLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def unpairTerminates (ρ:Nat→M) (n:M) : Prop := ∀h x y:M,
 nativeReaches (unpairState ρ 11 n h x y)
 (unpairState ρ 19 0 h (modelUnpairLeft (n+modelCantor x y)) (modelUnpairRight (n+modelCantor x y)))
noncomputable def unpairLoopFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 11) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))))))))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 2)]) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 2)]) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.numeral 19) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))))))))))))))))))))))))))))
lemma unpairLoopFormula_eval (ρ:Nat→M) (n:M) : unpairLoopFormula.Eval ![n] ρ ↔ unpairTerminates ρ n := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b := graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hl (z a:M) : unpairLeftGraph.val.Evalb ![z,a] ↔ z=modelUnpairLeft a := graphValue_spec unpairLeftGraph unpairLeftGraph_total z ![a]
 have hr (z a:M) : unpairRightGraph.val.Evalb ![z,a] ↔ z=modelUnpairRight a := graphValue_spec unpairRightGraph unpairRightGraph_total z ![a]
 simp [unpairLoopFormula,unpairTerminates,nativeReaches,unpairState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast,hc,hl,hr]
noncomputable def unpairLoop_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>unpairTerminates ρ (v 0)) := by
 refine ⟨unpairLoopFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (unpairLoopFormula_eval ρ (v 0)).symm
/-- Actual source11..18 outer loop; arbitrary model-sized input and retained registers. -/
theorem unpair_loop_terminates (ρ:Nat→M) : ∀n:M,unpairTerminates ρ n := by
 apply (unpairLoop_certificate ρ).induction
 · change unpairTerminates ρ 0
   intro h x y
   change nativeReaches (unpairState ρ 11 0 h x y) (unpairState ρ 19 0 h (modelUnpairLeft (0+modelCantor x y)) (modelUnpairRight (0+modelCantor x y)))
   rw [zero_add,modelUnpairLeft_pair,modelUnpairRight_pair]
   exact nativeReaches_step (unpair_step11_zero ρ 0 h x y)
 · intro n ih
   change unpairTerminates ρ n at ih
   change unpairTerminates ρ (n+1)
   intro h x y
   change nativeReaches (unpairState ρ 11 (n+1) h x y) (unpairState ρ 19 0 h (modelUnpairLeft (n+1+modelCantor x y)) (modelUnpairRight (n+1+modelCantor x y)))
   by_cases hx:x=0
   · subst x
     have ht:=ih h (y+1) 0
     change nativeReaches _ (unpairState ρ 19 0 h (modelUnpairLeft (n+modelCantor (y+1) 0)) (modelUnpairRight (n+modelCantor (y+1) 0))) at ht
     have he:n+modelCantor (y+1) 0=n+1+modelCantor 0 y := by rw [modelCantor_next_axis]; ac_rfl
     rw [he] at ht
     exact nativeReaches_trans (unpair_round_zero ρ n h y) ht
   · have hp:0<x:=pos_iff_ne_zero.mpr hx
     obtain ⟨a,ha⟩:=eq_succ_of_pos hp
     subst x
     have ht:=ih h a (y+1)
     change nativeReaches _ (unpairState ρ 19 0 h (modelUnpairLeft (n+modelCantor a (y+1))) (modelUnpairRight (n+modelCantor a (y+1)))) at ht
     have he:n+modelCantor a (y+1)=n+1+modelCantor (a+1) y := by rw [modelCantor_next_diagonal]; ac_rfl
     rw [he] at ht
     exact nativeReaches_trans (unpair_round_positive ρ n h a y) ht
end ZF209.NativeSource
end

section
/-! unit: ModelNativeUnpair (from ProofSources/ModelNativeUnpair.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma unpair_restoreY (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 19 w h x y) (unpairState ρ 22 (w+y) h x 0) := by
 let frame:Nat→M:=fun i=>if i=7 then h else if i=8 then x else ρ i
 have ht:=restoreY_terminates frame y w
 simpa [restoreYTerminates,nativeReaches,restoreYState,unpairState,frame] using ht
lemma unpair_restoreX (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 22 w h x y) (unpairState ρ 25 w (h+x) 0 y) := by
 let frame:Nat→M:=fun i=>if i=0 then w else if i=5 then y else ρ i
 have ht:=restoreX_terminates frame x h
 simpa [restoreXTerminates,nativeReaches,restoreXState,unpairState,frame] using ht
/-- Full literal native unpair rule, valid for arbitrary PA-model input n.
All five unmentioned scalar registers stay arbitrary and unchanged. -/
theorem native_unpair (ρ:Nat→M) (n:M) :
 nativeReaches (unpairState ρ 11 n 0 0 0)
 (unpairState ρ 25 (modelUnpairRight n) (modelUnpairLeft n) 0 0) := by
 have body:=unpair_loop_terminates ρ n 0 0 0
 change nativeReaches _ (unpairState ρ 19 0 0 (modelUnpairLeft (n+modelCantor 0 0)) (modelUnpairRight (n+modelCantor 0 0))) at body
 rw [modelCantor_zero,add_zero] at body
 have hy:=unpair_restoreY ρ 0 0 (modelUnpairLeft n) (modelUnpairRight n)
 rw [zero_add] at hy
 have hx:=unpair_restoreX ρ (modelUnpairRight n) 0 (modelUnpairLeft n) 0
 rw [zero_add] at hx
 exact nativeReaches_trans body (nativeReaches_trans hy hx)
end ZF209.NativeSource
end

section
/-! unit: ModelNativeSTransfer (from ProofSources/ModelNativeSTransfer.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSTransfer
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def transferState (ρ:Nat→M) (pc y x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,y,ρ 3,ρ 4,ρ 5,ρ 6,ρ 7,x]⟩
def transferTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (transferState ρ 4329 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (transferState ρ 4332 0 (x+y))
noncomputable def transferFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 4329) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 4332) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> (![]))))))))))))))))))))))
lemma transferFormula_eval (ρ:Nat→M) (y:M) : transferFormula.Eval ![y] ρ ↔ transferTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [transferFormula,transferTerminates,transferState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def transfer_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>transferTerminates ρ (v 0)) := by
 refine ⟨transferFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (transferFormula_eval ρ (v 0)).symm
private lemma extend_from {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero (ρ:Nat→M) (x:M) : programStep (transferState ρ 4329 0 x) (transferState ρ 4332 0 x) := by
 refine ⟨4329,by decide,by simp [transferState],.dec 2 4332 4330,by decide,?_⟩
 simp [NativeSource.execute,transferState,registerIndex]
private lemma step_dec (ρ:Nat→M) (y x:M) : programStep (transferState ρ 4329 (y+1) x) (transferState ρ 4330 y x) := by
 refine ⟨4329,by decide,by simp [transferState],.dec 2 4332 4330,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (transferState ρ 4329 (y+1) x).registers (registerIndex 2)≠0 from by change y+1≠0; simp)]
 change some ⟨(4330:M),fun j=>if j.val=2 then modelPredecessor ((transferState ρ 4329 (y+1) x).registers j) else (transferState ρ 4329 (y+1) x).registers j⟩=some (transferState ρ 4330 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [transferState,modelPredecessor_succ]
private lemma step_inc (ρ:Nat→M) (y x:M) : programStep (transferState ρ 4330 y x) (transferState ρ 4331 y (x+1)) := by
 refine ⟨4330,by decide,by simp [transferState],.inc 8 4331,by decide,?_⟩
 simp only [NativeSource.execute,transferState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump (ρ:Nat→M) (y x:M) : programStep (transferState ρ 4331 y x) (transferState ρ 4329 y x) := by
 refine ⟨4331,by decide,by simp [transferState],.jump 4329,by decide,?_⟩
 simp [NativeSource.execute,transferState]
theorem transfer_terminates (ρ:Nat→M) : ∀y:M,transferTerminates ρ y := by
 apply (transfer_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (transferState ρ 4332 0 x)) hist,extend_from _ _ hr hh (step_zero ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from _ _ hr hh (step_dec ρ y x)
   have h2:=extend_from _ _ h1 (modelListHead_cons _ _) (step_inc ρ y x)
   have h3:=extend_from _ _ h2 (modelListHead_cons _ _) (step_jump ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.NativeSTransfer
end

section
/-! unit: ModelNativeSRestore (from ProofSources/ModelNativeSRestore.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSRestore
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def restoreXState (ρ:Nat→M) (pc y x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4,ρ 5,ρ 6,x,y]⟩
def restoreXTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (restoreXState ρ 4336 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (restoreXState ρ 4339 0 (x+y))
noncomputable def restoreXFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 4336) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 4339) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))))))))))))))))))
lemma restoreXFormula_eval (ρ:Nat→M) (y:M) : restoreXFormula.Eval ![y] ρ ↔ restoreXTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [restoreXFormula,restoreXTerminates,restoreXState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def restoreX_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>restoreXTerminates ρ (v 0)) := by
 refine ⟨restoreXFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (restoreXFormula_eval ρ (v 0)).symm
private lemma extend_from_31515 {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero_31515 (ρ:Nat→M) (x:M) : programStep (restoreXState ρ 4336 0 x) (restoreXState ρ 4339 0 x) := by
 refine ⟨4336,by decide,by simp [restoreXState],.dec 8 4339 4337,by decide,?_⟩
 simp [NativeSource.execute,restoreXState,registerIndex]
private lemma step_dec_31515 (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 4336 (y+1) x) (restoreXState ρ 4337 y x) := by
 refine ⟨4336,by decide,by simp [restoreXState],.dec 8 4339 4337,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (restoreXState ρ 4336 (y+1) x).registers (registerIndex 8)≠0 from by change y+1≠0; simp)]
 change some ⟨(4337:M),fun j=>if j.val=8 then modelPredecessor ((restoreXState ρ 4336 (y+1) x).registers j) else (restoreXState ρ 4336 (y+1) x).registers j⟩=some (restoreXState ρ 4337 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [restoreXState,modelPredecessor_succ]
private lemma step_inc_31515 (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 4337 y x) (restoreXState ρ 4338 y (x+1)) := by
 refine ⟨4337,by decide,by simp [restoreXState],.inc 7 4338,by decide,?_⟩
 simp only [NativeSource.execute,restoreXState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump_31515 (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 4338 y x) (restoreXState ρ 4336 y x) := by
 refine ⟨4338,by decide,by simp [restoreXState],.jump 4336,by decide,?_⟩
 simp [NativeSource.execute,restoreXState]
theorem restoreX_terminates (ρ:Nat→M) : ∀y:M,restoreXTerminates ρ y := by
 apply (restoreX_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (restoreXState ρ 4339 0 x)) hist,extend_from_31515 _ _ hr hh (step_zero_31515 ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from_31515 _ _ hr hh (step_dec_31515 ρ y x)
   have h2:=extend_from_31515 _ _ h1 (modelListHead_cons _ _) (step_inc_31515 ρ y x)
   have h3:=extend_from_31515 _ _ h2 (modelListHead_cons _ _) (step_jump_31515 ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.NativeSRestore
end

section
/-! unit: ModelNativeSDrainSteps (from ProofSources/ModelNativeSDrainSteps.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSDrain
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def drainState (ρ:Nat→M) (pc n l x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,l,ρ 3,ρ 4,ρ 5,ρ 6,n,x]⟩
lemma drain_step27_zero (ρ:Nat→M) (n l x:M) : programStep (drainState ρ 4332 0 l x) (drainState ρ 4336 0 l x) := by
 refine ⟨4332,by decide,by simp [drainState],.dec 7 4336 4333,by decide,?_⟩
 simp [NativeSource.execute,drainState,registerIndex]
lemma drain_step27_dec (ρ:Nat→M) (n l x:M) : programStep (drainState ρ 4332 (n+1) l x) (drainState ρ 4333 n l x) := by
 refine ⟨4332,by decide,by simp [drainState],.dec 7 4336 4333,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (drainState ρ 4332 (n+1) l x).registers (registerIndex 7)≠0 from by change n+1≠0; simp)]
 change some ⟨(4333:M),fun j=>if j.val=7 then modelPredecessor ((drainState ρ 4332 (n+1) l x).registers j) else (drainState ρ 4332 (n+1) l x).registers j⟩=some (drainState ρ 4333 n l x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [drainState,modelPredecessor_succ]
lemma drain_step28_inc (ρ:Nat→M) (n l x:M) : programStep (drainState ρ 4333 n l x) (drainState ρ 4334 n (l+1) x) := by
 refine ⟨4333,by decide,by simp [drainState],.inc 2 4334,by decide,?_⟩
 simp only [NativeSource.execute,drainState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [drainState,modelPredecessor_succ]
lemma drain_step29_inc (ρ:Nat→M) (n l x:M) : programStep (drainState ρ 4334 n l x) (drainState ρ 4335 n l (x+1)) := by
 refine ⟨4334,by decide,by simp [drainState],.inc 8 4335,by decide,?_⟩
 simp only [NativeSource.execute,drainState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [drainState,modelPredecessor_succ]
lemma drain_step30_jump (ρ:Nat→M) (n l x:M) : programStep (drainState ρ 4335 n l x) (drainState ρ 4332 n l x) := by
 refine ⟨4335,by decide,by simp [drainState],.jump 4332,by decide,?_⟩
 simp [NativeSource.execute,drainState,registerIndex]
end ZF209.NativeSDrain
end

section
/-! unit: ModelNativeSDrain (from ProofSources/ModelNativeSDrain.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSDrain
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def drainTerminates (ρ:Nat→M) (n:M) : Prop := ∀l x:M,
 nativeReaches (drainState ρ 4332 n l x) (drainState ρ 4336 0 (l+n) (x+n))
noncomputable def drainFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 4332) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 4336) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 7)]) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 7)]) :> (![])))))))))))))))))))))))
lemma drainFormula_eval (ρ:Nat→M) (n:M) : drainFormula.Eval ![n] ρ ↔ drainTerminates ρ n := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [drainFormula,drainTerminates,nativeReaches,drainState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def drain_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>drainTerminates ρ (v 0)) := by
 refine ⟨drainFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (drainFormula_eval ρ (v 0)).symm
theorem drain_terminates (ρ:Nat→M) : ∀n:M,drainTerminates ρ n := by
 apply (drain_certificate ρ).induction
 · change drainTerminates ρ 0
   intro l x
   change nativeReaches _ (drainState ρ 4336 0 (l+0) (x+0))
   rw [add_zero,add_zero]
   exact nativeReaches_step (drain_step27_zero ρ 0 l x)
 · intro n ih
   change drainTerminates ρ n at ih
   change drainTerminates ρ (n+1)
   intro l x
   have hr:=nativeReaches_trans (nativeReaches_step (drain_step27_dec ρ n l x))
    (nativeReaches_trans (nativeReaches_step (drain_step28_inc ρ n l x))
    (nativeReaches_trans (nativeReaches_step (drain_step29_inc ρ n (l+1) x))
    (nativeReaches_step (drain_step30_jump ρ n (l+1) (x+1)))))
   have ht:=ih (l+1) (x+1)
   change nativeReaches _ (drainState ρ 4336 0 ((l+1)+n) ((x+1)+n)) at ht
   have hl:(l+1)+n=l+(n+1):=by ac_rfl
   have hx:(x+1)+n=x+(n+1):=by ac_rfl
   rw [hl,hx] at ht
   exact nativeReaches_trans hr ht
end ZF209.NativeSDrain
end

section
/-! unit: ModelNativeSStage (from ProofSources/ModelNativeSStage.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSStage
open ZF209.NativeSource ZFR.ArithmeticRepresentation M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def stageState (ρ:Nat→M) (pc t h x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,t,ρ 3,ρ 4,ρ 5,ρ 6,h,x]⟩
lemma stage_transfer (ρ:Nat→M) (t h x:M) : nativeReaches (stageState ρ 4329 t h x) (stageState ρ 4332 0 h (x+t)) := by
 let frame:Nat→M:=fun i=>if i=7 then h else ρ i
 have ht:=NativeSTransfer.transfer_terminates frame t x
 simpa [NativeSTransfer.transferTerminates,NativeSTransfer.transferState,stageState,nativeReaches,frame] using ht
lemma stage_drain (ρ:Nat→M) (t h x:M) : nativeReaches (stageState ρ 4332 t h x) (stageState ρ 4336 (t+h) 0 (x+h)) := by
 have ht:=NativeSDrain.drain_terminates ρ h t x
 exact ht
lemma stage_restore (ρ:Nat→M) (t h x:M) : nativeReaches (stageState ρ 4336 t h x) (stageState ρ 4339 t (h+x) 0) := by
 let frame:Nat→M:=fun i=>if i=2 then t else ρ i
 have ht:=NativeSRestore.restoreX_terminates frame x h
 simpa [NativeSRestore.restoreXTerminates,NativeSRestore.restoreXState,stageState,nativeReaches,frame] using ht
lemma stage_inc (ρ:Nat→M) (t h x:M) : programStep (stageState ρ 4339 t h x) (stageState ρ 4340 t h (x+1)) := by
 refine ⟨4339,by decide,by simp [stageState],.inc 8 4340,by decide,?_⟩
 simp only [NativeSource.execute,stageState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh:j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
lemma stage_jump (ρ:Nat→M) (t h x:M) : programStep (stageState ρ 4340 t h x) (stageState ρ 0 t h x) := by
 refine ⟨4340,by decide,by simp [stageState],.jump 0,by decide,?_⟩
 simp [NativeSource.execute,stageState]
/-- Exact literal SHIFT staging, before shared equality guard. -/
theorem native_shift_stage (ρ:Nat→M) (t h:M) : nativeReaches (stageState ρ 4329 t h 0) (stageState ρ 0 h (t+h) 1) := by
 have h1:=stage_transfer ρ t h 0
 rw [zero_add] at h1
 have h2:=stage_drain ρ 0 h t
 rw [zero_add] at h2
 have h3:=stage_restore ρ h 0 (t+h)
 rw [zero_add] at h3
 have h4:=stage_inc ρ h (t+h) 0
 rw [zero_add] at h4
 exact nativeReaches_trans h1 (nativeReaches_trans h2 (nativeReaches_trans h3
  (nativeReaches_trans (nativeReaches_step h4) (nativeReaches_step (stage_jump ρ h (t+h) 1)))))
end ZF209.NativeSStage
end

section
/-! unit: ModelNativeFetchLoops (from ProofSources/ModelNativeFetchLoops.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeFetch
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def drainTerminates (ρ:Nat→M) (n:M) : Prop := ∀l x:M,
 nativeReaches (fetchState ρ 27 n l x) (fetchState ρ 31 0 (l+n) (x+n))
noncomputable def drainFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 27) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 31) :> ((Semiterm.fvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 7)]) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 7) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 7)]) :> (![])))))))))))))))))))))))
lemma drainFormula_eval (ρ:Nat→M) (n:M) : drainFormula.Eval ![n] ρ ↔ drainTerminates ρ n := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [drainFormula,drainTerminates,nativeReaches,fetchState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def drain_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>drainTerminates ρ (v 0)) := by
 refine ⟨drainFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (drainFormula_eval ρ (v 0)).symm
theorem drain_terminates (ρ:Nat→M) : ∀n:M,drainTerminates ρ n := by
 apply (drain_certificate ρ).induction
 · change drainTerminates ρ 0
   intro l x
   change nativeReaches _ (fetchState ρ 31 0 (l+0) (x+0))
   rw [add_zero,add_zero]
   exact nativeReaches_step (fetch_step27_zero ρ 0 l x)
 · intro n ih
   change drainTerminates ρ n at ih
   change drainTerminates ρ (n+1)
   intro l x
   have hr:=nativeReaches_trans (nativeReaches_step (fetch_step27_dec ρ n l x))
    (nativeReaches_trans (nativeReaches_step (fetch_step28_inc ρ n l x))
    (nativeReaches_trans (nativeReaches_step (fetch_step29_inc ρ n (l+1) x))
    (nativeReaches_step (fetch_step30_jump ρ n (l+1) (x+1)))))
   have ht:=ih (l+1) (x+1)
   change nativeReaches _ (fetchState ρ 31 0 ((l+1)+n) ((x+1)+n)) at ht
   have hl:(l+1)+n=l+(n+1):=by ac_rfl
   have hx:(x+1)+n=x+(n+1):=by ac_rfl
   rw [hl,hx] at ht
   exact nativeReaches_trans hr ht
def restoreTerminates (ρ:Nat→M) (x:M) : Prop := ∀n l:M,
 nativeReaches (fetchState ρ 31 n l x) (fetchState ρ 34 (n+x+1) l 0)
noncomputable def restoreFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 31) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 34) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 7)]), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))))))))))))))))))))))
lemma restoreFormula_eval (ρ:Nat→M) (x:M) : restoreFormula.Eval ![x] ρ ↔ restoreTerminates ρ x := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [restoreFormula,restoreTerminates,nativeReaches,fetchState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def restore_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>restoreTerminates ρ (v 0)) := by
 refine ⟨restoreFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (restoreFormula_eval ρ (v 0)).symm
theorem restore_terminates (ρ:Nat→M) : ∀x:M,restoreTerminates ρ x := by
 apply (restore_certificate ρ).induction
 · change restoreTerminates ρ 0
   intro n l
   change nativeReaches _ (fetchState ρ 34 (n+0+1) l 0)
   rw [add_zero]
   exact nativeReaches_trans (nativeReaches_step (fetch_step31_inc ρ n l 0))
    (nativeReaches_step (fetch_step32_zero ρ (n+1) l 0))
 · intro x ih
   change restoreTerminates ρ x at ih
   change restoreTerminates ρ (x+1)
   intro n l
   have hr:=nativeReaches_trans (nativeReaches_step (fetch_step31_inc ρ n l (x+1)))
    (nativeReaches_trans (nativeReaches_step (fetch_step32_dec ρ (n+1) l x))
    (nativeReaches_step (fetch_step33_jump ρ (n+1) l x)))
   have ht:=ih (n+1) l
   change nativeReaches _ (fetchState ρ 34 ((n+1)+x+1) l 0) at ht
   have hn:(n+1)+x+1=n+(x+1)+1:=by ac_rfl
   rw [hn] at ht
   exact nativeReaches_trans hr ht
end ZF209.NativeFetch
end

section
/-! unit: ModelNativeFetch (from ProofSources/ModelNativeFetch.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeFetch
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma fetchPrefix_positive (ρ:Nat→M) (n l:M) : nativeReaches (fetchState ρ 25 n (l+1) 0) (fetchState ρ 34 n l 0) :=
 nativeReaches_trans (nativeReaches_step (fetch_step25_dec ρ n l 0)) (nativeReaches_step (fetch_step26_jump ρ n l 0))
lemma fetchPrefix_fresh (ρ:Nat→M) (n:M) : nativeReaches (fetchState ρ 25 n 0 0) (fetchState ρ 34 (n+1) n 0) := by
 have hd:=drain_terminates ρ n 0 0
 change nativeReaches _ (fetchState ρ 31 0 (0+n) (0+n)) at hd
 rw [zero_add] at hd
 have hr:=restore_terminates ρ n 0 n
 change nativeReaches _ (fetchState ρ 34 (0+n+1) n 0) at hr
 rw [zero_add] at hr
 exact nativeReaches_trans (nativeReaches_step (fetch_step25_zero ρ n 0 0)) (nativeReaches_trans hd hr)
noncomputable def cleanFrame (ρ:Nat→M) : Nat→M := fun i=>if i=4 ∨ i=5 then 0 else ρ i
noncomputable def fetchStart (ρ:Nat→M) (n l:M) := fetchState (cleanFrame ρ) 25 n l 0
noncomputable def fetchSelected (ρ:Nat→M) (n seed:M) : NativeSource.State M :=
 ⟨48,![ρ 0,modelUnpairRight seed,ρ 2,ρ 3,modelUnpairLeft seed,0,n,ρ 7,0]⟩
lemma fetch_decode (ρ:Nat→M) (n seed:M) :
 nativeReaches (fetchState (cleanFrame ρ) 34 n seed 0) (fetchSelected ρ n seed) := by
 let frame:Nat→M:=fun i=>if i=6 then n else cleanFrame ρ i
 have ht:=ResidualSource.native_unpair frame seed
 simpa [ResidualSource.unpairState,fetchSelected,fetchState,frame,cleanFrame] using ht
lemma native_fetch_fresh (ρ:Nat→M) (n:M) : nativeReaches (fetchStart ρ n 0) (fetchSelected ρ (n+1) n) :=
 nativeReaches_trans (fetchPrefix_fresh (cleanFrame ρ) n) (fetch_decode ρ (n+1) n)
lemma native_fetch_positive (ρ:Nat→M) (n l:M) : nativeReaches (fetchStart ρ n (l+1)) (fetchSelected ρ n l) :=
 nativeReaches_trans (fetchPrefix_positive (cleanFrame ρ) n l) (fetch_decode ρ n l)
/-- Native fresh/residual fetch with exact counter update; all retained command registers unchanged. -/
theorem native_fetch (ρ:Nat→M) (n l:M) : nativeReaches (fetchStart ρ n l)
 (fetchSelected ρ (if l=0 then n+1 else n) (if l=0 then n else modelPredecessor l)) := by
 by_cases hl:l=0
 · subst l
   simpa only [ite_true] using native_fetch_fresh ρ n
 · obtain ⟨p,hp⟩:=eq_succ_of_pos (pos_iff_ne_zero.mpr hl)
   subst l
   simpa only [if_neg hl,modelPredecessor_succ] using native_fetch_positive ρ n p
end ZF209.NativeFetch
end


