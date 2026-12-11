-- Prove2me | Definitions.hex_50.hex_44.Def_ZF209Chunk52_g2u
-- name    : ZF209Chunk52_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:46:29.637114+00:00
-- url     : https://prove2.me/theorems/50442bc5-7d46-5334-a458-06c3ace8cd6d
-- title:
--   ZF209Chunk52_g2u
-- statement:
--   ZF209Chunk52_g2u is the next chunk in the ZF209 development, importing the published ZF209Chunk51_g2u module together with the published AesopInit, 47r2_g2u, 48_g2u, 49_g2u and 50_g2u modules and Std. It contains the model native/residual restore and unpair loop units, continuing the section-boundary decomposition for server-feasible verification.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Definitions.hex_23.hex_b4.Def_ZF209Chunk51_g2u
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
/-! unit: ModelNativeRestoreXLoop (from ProofSources/ModelNativeRestoreXLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def restoreXState (ρ:Nat→M) (pc y x:M) : State M :=
 ⟨pc,![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4,ρ 5,ρ 6,x,y]⟩
def restoreXTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (restoreXState ρ 22 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (restoreXState ρ 25 0 (x+y))
noncomputable def restoreXFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 22) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 25) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))))))))))))))))))
lemma restoreXFormula_eval (ρ:Nat→M) (y:M) : restoreXFormula.Eval ![y] ρ ↔ restoreXTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [restoreXFormula,restoreXTerminates,restoreXState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def restoreX_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>restoreXTerminates ρ (v 0)) := by
 refine ⟨restoreXFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (restoreXFormula_eval ρ (v 0)).symm
private lemma extend_from {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero (ρ:Nat→M) (x:M) : programStep (restoreXState ρ 22 0 x) (restoreXState ρ 25 0 x) := by
 refine ⟨22,by decide,by simp [restoreXState],.dec 8 25 23,by decide,?_⟩
 simp [execute,restoreXState,registerIndex]
private lemma step_dec (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 22 (y+1) x) (restoreXState ρ 23 y x) := by
 refine ⟨22,by decide,by simp [restoreXState],.dec 8 25 23,by decide,?_⟩
 unfold execute
 dsimp only
 rw [if_neg (show (restoreXState ρ 22 (y+1) x).registers (registerIndex 8)≠0 from by change y+1≠0; simp)]
 change some ⟨(23:M),fun j=>if j.val=8 then modelPredecessor ((restoreXState ρ 22 (y+1) x).registers j) else (restoreXState ρ 22 (y+1) x).registers j⟩=some (restoreXState ρ 23 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [restoreXState,modelPredecessor_succ]
private lemma step_inc (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 23 y x) (restoreXState ρ 24 y (x+1)) := by
 refine ⟨23,by decide,by simp [restoreXState],.inc 7 24,by decide,?_⟩
 simp only [execute,restoreXState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 24 y x) (restoreXState ρ 22 y x) := by
 refine ⟨24,by decide,by simp [restoreXState],.jump 22,by decide,?_⟩
 simp [execute,restoreXState]
theorem restoreX_terminates (ρ:Nat→M) : ∀y:M,restoreXTerminates ρ y := by
 apply (restoreX_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (restoreXState ρ 25 0 x)) hist,extend_from _ _ hr hh (step_zero ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from _ _ hr hh (step_dec ρ y x)
   have h2:=extend_from _ _ h1 (modelListHead_cons _ _) (step_inc ρ y x)
   have h3:=extend_from _ _ h2 (modelListHead_cons _ _) (step_jump ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.NativeSource
end

section
/-! unit: ModelNativeUnpairRound (from ProofSources/ModelNativeUnpairRound.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def nativeReaches (s t:State M) : Prop := ∀initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode s →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode t
lemma nativeReaches_step {s t:State M} (h:programStep s t) : nativeReaches s t := by
 intro initial hist hr hh
 refine ⟨modelListCons (stateCode t) hist,?_,modelListHead_cons _ _⟩
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,h⟩
lemma nativeReaches_trans {s t u:State M} (a:nativeReaches s t) (b:nativeReaches t u) : nativeReaches s u := by
 intro initial hist hr hh
 obtain ⟨out,ho,he⟩:=a initial hist hr hh
 exact b initial out ho he
noncomputable def unpairState (ρ:Nat→M) (pc w h x y:M) : State M :=
 ⟨pc,![w,ρ 1,ρ 2,ρ 3,ρ 4,y,ρ 6,h,x]⟩
lemma unpair_step11_zero (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 11 0 h x y) (unpairState ρ 19 0 h x y) := by
 refine ⟨11,by decide,by simp [unpairState],.dec 0 19 12,by decide,?_⟩
 simp [execute,unpairState,registerIndex]
lemma unpair_step11_dec (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 11 (w+1) h x y) (unpairState ρ 12 w h x y) := by
 refine ⟨11,by decide,by simp [unpairState],.dec 0 19 12,by decide,?_⟩
 unfold execute
 dsimp only
 rw [if_neg (show (unpairState ρ 11 (w+1) h x y).registers (registerIndex 0)≠0 from by change w+1≠0; simp)]
 change some ⟨(12:M),fun j=>if j.val=0 then modelPredecessor ((unpairState ρ 11 (w+1) h x y).registers j) else (unpairState ρ 11 (w+1) h x y).registers j⟩=some (unpairState ρ 12 w h x y)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [unpairState,modelPredecessor_succ]
lemma unpair_step12_inc (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 12 w h x y) (unpairState ρ 13 w h x (y+1)) := by
 refine ⟨12,by decide,by simp [unpairState],.inc 5 13,by decide,?_⟩
 simp only [execute,unpairState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [unpairState,modelPredecessor_succ]
lemma unpair_step13_zero (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 13 w h 0 y) (unpairState ρ 15 w h 0 y) := by
 refine ⟨13,by decide,by simp [unpairState],.dec 8 15 14,by decide,?_⟩
 simp [execute,unpairState,registerIndex]
lemma unpair_step13_dec (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 13 w h (x+1) y) (unpairState ρ 14 w h x y) := by
 refine ⟨13,by decide,by simp [unpairState],.dec 8 15 14,by decide,?_⟩
 unfold execute
 dsimp only
 rw [if_neg (show (unpairState ρ 13 w h (x+1) y).registers (registerIndex 8)≠0 from by change x+1≠0; simp)]
 change some ⟨(14:M),fun j=>if j.val=8 then modelPredecessor ((unpairState ρ 13 w h (x+1) y).registers j) else (unpairState ρ 13 w h (x+1) y).registers j⟩=some (unpairState ρ 14 w h x y)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [unpairState,modelPredecessor_succ]
lemma unpair_step14_jump (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 14 w h x y) (unpairState ρ 18 w h x y) := by
 refine ⟨14,by decide,by simp [unpairState],.jump 18,by decide,?_⟩
 simp [execute,unpairState,registerIndex]
lemma unpair_step18_jump (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 18 w h x y) (unpairState ρ 11 w h x y) := by
 refine ⟨18,by decide,by simp [unpairState],.jump 11,by decide,?_⟩
 simp [execute,unpairState,registerIndex]
lemma unpair_round_positive (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 11 (w+1) h (x+1) y) (unpairState ρ 11 w h x (y+1)) := by
 apply nativeReaches_trans (nativeReaches_step (unpair_step11_dec ρ w h (x+1) y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step12_inc ρ w h (x+1) y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step13_dec ρ w h x (y+1)))
 exact nativeReaches_trans (nativeReaches_step (unpair_step14_jump ρ w h x (y+1)))
   (nativeReaches_step (unpair_step18_jump ρ w h x (y+1)))
lemma unpair_transfer (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 15 w h x y) (unpairState ρ 18 w h (x+y) 0) := by
 let frame:Nat→M:=fun i=>if i=0 then w else if i=7 then h else ρ i
 have ht:=transfer_terminates frame y x
 simpa [transferTerminates,nativeReaches,transferState,unpairState,frame] using ht
lemma unpair_round_zero (ρ:Nat→M) (w h y:M) :
 nativeReaches (unpairState ρ 11 (w+1) h 0 y) (unpairState ρ 11 w h (y+1) 0) := by
 apply nativeReaches_trans (nativeReaches_step (unpair_step11_dec ρ w h 0 y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step12_inc ρ w h 0 y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step13_zero ρ w h 0 (y+1)))
 have ht:=unpair_transfer ρ w h 0 (y+1)
 simp only [zero_add] at ht
 exact nativeReaches_trans ht (nativeReaches_step (unpair_step18_jump ρ w h (y+1) 0))
end ZF209.NativeSource
end

section
/-! unit: ModelResidualRestoreYLoop (from ProofSources/ModelResidualRestoreYLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ResidualSource
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def restoreYState (ρ:Nat→M) (pc y x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,x,ρ 2,ρ 3,ρ 4,y,ρ 6,ρ 7,ρ 8]⟩
def restoreYTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (restoreYState ρ 42 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (restoreYState ρ 45 0 (x+y))
noncomputable def restoreYFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 42) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((Semiterm.fvar 8) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 45) :> ((Semiterm.fvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((Semiterm.fvar 8) :> (![]))))))))))))))))))))))
lemma restoreYFormula_eval (ρ:Nat→M) (y:M) : restoreYFormula.Eval ![y] ρ ↔ restoreYTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [restoreYFormula,restoreYTerminates,restoreYState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def restoreY_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>restoreYTerminates ρ (v 0)) := by
 refine ⟨restoreYFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (restoreYFormula_eval ρ (v 0)).symm
private lemma extend_from_40338 {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero_40338 (ρ:Nat→M) (x:M) : programStep (restoreYState ρ 42 0 x) (restoreYState ρ 45 0 x) := by
 refine ⟨42,by decide,by simp [restoreYState],.dec 5 45 43,by decide,?_⟩
 simp [NativeSource.execute,restoreYState,registerIndex]
private lemma step_dec_40338 (ρ:Nat→M) (y x:M) : programStep (restoreYState ρ 42 (y+1) x) (restoreYState ρ 43 y x) := by
 refine ⟨42,by decide,by simp [restoreYState],.dec 5 45 43,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (restoreYState ρ 42 (y+1) x).registers (registerIndex 5)≠0 from by change y+1≠0; simp)]
 change some ⟨(43:M),fun j=>if j.val=5 then modelPredecessor ((restoreYState ρ 42 (y+1) x).registers j) else (restoreYState ρ 42 (y+1) x).registers j⟩=some (restoreYState ρ 43 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [restoreYState,modelPredecessor_succ]
private lemma step_inc_40338 (ρ:Nat→M) (y x:M) : programStep (restoreYState ρ 43 y x) (restoreYState ρ 44 y (x+1)) := by
 refine ⟨43,by decide,by simp [restoreYState],.inc 1 44,by decide,?_⟩
 simp only [NativeSource.execute,restoreYState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump_40338 (ρ:Nat→M) (y x:M) : programStep (restoreYState ρ 44 y x) (restoreYState ρ 42 y x) := by
 refine ⟨44,by decide,by simp [restoreYState],.jump 42,by decide,?_⟩
 simp [NativeSource.execute,restoreYState]
theorem restoreY_terminates (ρ:Nat→M) : ∀y:M,restoreYTerminates ρ y := by
 apply (restoreY_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (restoreYState ρ 45 0 x)) hist,extend_from_40338 _ _ hr hh (step_zero_40338 ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from_40338 _ _ hr hh (step_dec_40338 ρ y x)
   have h2:=extend_from_40338 _ _ h1 (modelListHead_cons _ _) (step_inc_40338 ρ y x)
   have h3:=extend_from_40338 _ _ h2 (modelListHead_cons _ _) (step_jump_40338 ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.ResidualSource
end

section
/-! unit: ModelResidualRestoreXLoop (from ProofSources/ModelResidualRestoreXLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ResidualSource
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def restoreXState (ρ:Nat→M) (pc y x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,ρ 2,ρ 3,x,ρ 5,ρ 6,ρ 7,y]⟩
def restoreXTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (restoreXState ρ 45 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (restoreXState ρ 48 0 (x+y))
noncomputable def restoreXFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 45) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 48) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))))))))))))))))))
lemma restoreXFormula_eval (ρ:Nat→M) (y:M) : restoreXFormula.Eval ![y] ρ ↔ restoreXTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [restoreXFormula,restoreXTerminates,restoreXState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def restoreX_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>restoreXTerminates ρ (v 0)) := by
 refine ⟨restoreXFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (restoreXFormula_eval ρ (v 0)).symm
private lemma extend_from_37906 {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero_37906 (ρ:Nat→M) (x:M) : programStep (restoreXState ρ 45 0 x) (restoreXState ρ 48 0 x) := by
 refine ⟨45,by decide,by simp [restoreXState],.dec 8 48 46,by decide,?_⟩
 simp [NativeSource.execute,restoreXState,registerIndex]
private lemma step_dec_37906 (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 45 (y+1) x) (restoreXState ρ 46 y x) := by
 refine ⟨45,by decide,by simp [restoreXState],.dec 8 48 46,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (restoreXState ρ 45 (y+1) x).registers (registerIndex 8)≠0 from by change y+1≠0; simp)]
 change some ⟨(46:M),fun j=>if j.val=8 then modelPredecessor ((restoreXState ρ 45 (y+1) x).registers j) else (restoreXState ρ 45 (y+1) x).registers j⟩=some (restoreXState ρ 46 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [restoreXState,modelPredecessor_succ]
private lemma step_inc_37906 (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 46 y x) (restoreXState ρ 47 y (x+1)) := by
 refine ⟨46,by decide,by simp [restoreXState],.inc 4 47,by decide,?_⟩
 simp only [NativeSource.execute,restoreXState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump_37906 (ρ:Nat→M) (y x:M) : programStep (restoreXState ρ 47 y x) (restoreXState ρ 45 y x) := by
 refine ⟨47,by decide,by simp [restoreXState],.jump 45,by decide,?_⟩
 simp [NativeSource.execute,restoreXState]
theorem restoreX_terminates (ρ:Nat→M) : ∀y:M,restoreXTerminates ρ y := by
 apply (restoreX_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (restoreXState ρ 48 0 x)) hist,extend_from_37906 _ _ hr hh (step_zero_37906 ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from_37906 _ _ hr hh (step_dec_37906 ρ y x)
   have h2:=extend_from_37906 _ _ h1 (modelListHead_cons _ _) (step_inc_37906 ρ y x)
   have h3:=extend_from_37906 _ _ h2 (modelListHead_cons _ _) (step_jump_37906 ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.ResidualSource
end

section
/-! unit: ModelResidualUnpairRound (from ProofSources/ModelResidualUnpairRound.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ResidualSource
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def unpairState (ρ:Nat→M) (pc w h x y:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,w,ρ 2,ρ 3,h,y,ρ 6,ρ 7,x]⟩
lemma unpair_step11_zero (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 34 0 h x y) (unpairState ρ 42 0 h x y) := by
 refine ⟨34,by decide,by simp [unpairState],.dec 1 42 35,by decide,?_⟩
 simp [NativeSource.execute,unpairState,registerIndex]
lemma unpair_step11_dec (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 34 (w+1) h x y) (unpairState ρ 35 w h x y) := by
 refine ⟨34,by decide,by simp [unpairState],.dec 1 42 35,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (unpairState ρ 34 (w+1) h x y).registers (registerIndex 1)≠0 from by change w+1≠0; simp)]
 change some ⟨(35:M),fun j=>if j.val=1 then modelPredecessor ((unpairState ρ 34 (w+1) h x y).registers j) else (unpairState ρ 34 (w+1) h x y).registers j⟩=some (unpairState ρ 35 w h x y)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [unpairState,modelPredecessor_succ]
lemma unpair_step12_inc (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 35 w h x y) (unpairState ρ 36 w h x (y+1)) := by
 refine ⟨35,by decide,by simp [unpairState],.inc 5 36,by decide,?_⟩
 simp only [NativeSource.execute,unpairState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [unpairState,modelPredecessor_succ]
lemma unpair_step13_zero (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 36 w h 0 y) (unpairState ρ 38 w h 0 y) := by
 refine ⟨36,by decide,by simp [unpairState],.dec 8 38 37,by decide,?_⟩
 simp [NativeSource.execute,unpairState,registerIndex]
lemma unpair_step13_dec (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 36 w h (x+1) y) (unpairState ρ 37 w h x y) := by
 refine ⟨36,by decide,by simp [unpairState],.dec 8 38 37,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (unpairState ρ 36 w h (x+1) y).registers (registerIndex 8)≠0 from by change x+1≠0; simp)]
 change some ⟨(37:M),fun j=>if j.val=8 then modelPredecessor ((unpairState ρ 36 w h (x+1) y).registers j) else (unpairState ρ 36 w h (x+1) y).registers j⟩=some (unpairState ρ 37 w h x y)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [unpairState,modelPredecessor_succ]
lemma unpair_step14_jump (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 37 w h x y) (unpairState ρ 41 w h x y) := by
 refine ⟨37,by decide,by simp [unpairState],.jump 41,by decide,?_⟩
 simp [NativeSource.execute,unpairState,registerIndex]
lemma unpair_step18_jump (ρ:Nat→M) (w h x y:M) : programStep (unpairState ρ 41 w h x y) (unpairState ρ 34 w h x y) := by
 refine ⟨41,by decide,by simp [unpairState],.jump 34,by decide,?_⟩
 simp [NativeSource.execute,unpairState,registerIndex]
lemma unpair_round_positive (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 34 (w+1) h (x+1) y) (unpairState ρ 34 w h x (y+1)) := by
 apply nativeReaches_trans (nativeReaches_step (unpair_step11_dec ρ w h (x+1) y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step12_inc ρ w h (x+1) y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step13_dec ρ w h x (y+1)))
 exact nativeReaches_trans (nativeReaches_step (unpair_step14_jump ρ w h x (y+1)))
   (nativeReaches_step (unpair_step18_jump ρ w h x (y+1)))
lemma unpair_transfer (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 38 w h x y) (unpairState ρ 41 w h (x+y) 0) := by
 let frame:Nat→M:=fun i=>if i=1 then w else if i=4 then h else ρ i
 have ht:=transfer_terminates frame y x
 simpa [transferTerminates,nativeReaches,transferState,unpairState,frame] using ht
lemma unpair_round_zero (ρ:Nat→M) (w h y:M) :
 nativeReaches (unpairState ρ 34 (w+1) h 0 y) (unpairState ρ 34 w h (y+1) 0) := by
 apply nativeReaches_trans (nativeReaches_step (unpair_step11_dec ρ w h 0 y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step12_inc ρ w h 0 y))
 apply nativeReaches_trans (nativeReaches_step (unpair_step13_zero ρ w h 0 (y+1)))
 have ht:=unpair_transfer ρ w h 0 (y+1)
 simp only [zero_add] at ht
 exact nativeReaches_trans ht (nativeReaches_step (unpair_step18_jump ρ w h (y+1) 0))
end ZF209.ResidualSource
end

section
/-! unit: ModelResidualUnpairLoop (from ProofSources/ModelResidualUnpairLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ResidualSource
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def unpairTerminates (ρ:Nat→M) (n:M) : Prop := ∀h x y:M,
 nativeReaches (unpairState ρ 34 n h x y)
 (unpairState ρ 42 0 h (modelUnpairLeft (n+modelCantor x y)) (modelUnpairRight (n+modelCantor x y)))
noncomputable def unpairLoopFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 34) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))))))))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 2)]) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.bvar 2)]) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.numeral 42) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))))))))))))))))))))))))))))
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
/-- Actual source11..41 outer loop; arbitrary model-sized input and retained registers. -/
theorem unpair_loop_terminates (ρ:Nat→M) : ∀n:M,unpairTerminates ρ n := by
 apply (unpairLoop_certificate ρ).induction
 · change unpairTerminates ρ 0
   intro h x y
   change nativeReaches (unpairState ρ 34 0 h x y) (unpairState ρ 42 0 h (modelUnpairLeft (0+modelCantor x y)) (modelUnpairRight (0+modelCantor x y)))
   rw [zero_add,modelUnpairLeft_pair,modelUnpairRight_pair]
   exact nativeReaches_step (unpair_step11_zero ρ 0 h x y)
 · intro n ih
   change unpairTerminates ρ n at ih
   change unpairTerminates ρ (n+1)
   intro h x y
   change nativeReaches (unpairState ρ 34 (n+1) h x y) (unpairState ρ 42 0 h (modelUnpairLeft (n+1+modelCantor x y)) (modelUnpairRight (n+1+modelCantor x y)))
   by_cases hx:x=0
   · subst x
     have ht:=ih h (y+1) 0
     change nativeReaches _ (unpairState ρ 42 0 h (modelUnpairLeft (n+modelCantor (y+1) 0)) (modelUnpairRight (n+modelCantor (y+1) 0))) at ht
     have he:n+modelCantor (y+1) 0=n+1+modelCantor 0 y := by rw [modelCantor_next_axis]; ac_rfl
     rw [he] at ht
     exact nativeReaches_trans (unpair_round_zero ρ n h y) ht
   · have hp:0<x:=pos_iff_ne_zero.mpr hx
     obtain ⟨a,ha⟩:=eq_succ_of_pos hp
     subst x
     have ht:=ih h a (y+1)
     change nativeReaches _ (unpairState ρ 42 0 h (modelUnpairLeft (n+modelCantor a (y+1))) (modelUnpairRight (n+modelCantor a (y+1)))) at ht
     have he:n+modelCantor a (y+1)=n+1+modelCantor (a+1) y := by rw [modelCantor_next_diagonal]; ac_rfl
     rw [he] at ht
     exact nativeReaches_trans (unpair_round_positive ρ n h a y) ht
end ZF209.ResidualSource
end

section
/-! unit: ModelResidualUnpair (from ProofSources/ModelResidualUnpair.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ResidualSource
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma unpair_restoreY (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 42 w h x y) (unpairState ρ 45 (w+y) h x 0) := by
 let frame:Nat→M:=fun i=>if i=4 then h else if i=8 then x else ρ i
 have ht:=restoreY_terminates frame y w
 simpa [restoreYTerminates,nativeReaches,restoreYState,unpairState,frame] using ht
lemma unpair_restoreX (ρ:Nat→M) (w h x y:M) :
 nativeReaches (unpairState ρ 45 w h x y) (unpairState ρ 48 w (h+x) 0 y) := by
 let frame:Nat→M:=fun i=>if i=1 then w else if i=5 then y else ρ i
 have ht:=restoreX_terminates frame x h
 simpa [restoreXTerminates,nativeReaches,restoreXState,unpairState,frame] using ht
/-- Full literal native unpair rule, valid for arbitrary PA-model input n.
All five unmentioned scalar registers stay arbitrary and unchanged. -/
theorem native_unpair (ρ:Nat→M) (n:M) :
 nativeReaches (unpairState ρ 34 n 0 0 0)
 (unpairState ρ 48 (modelUnpairRight n) (modelUnpairLeft n) 0 0) := by
 have body:=unpair_loop_terminates ρ n 0 0 0
 change nativeReaches _ (unpairState ρ 42 0 0 (modelUnpairLeft (n+modelCantor 0 0)) (modelUnpairRight (n+modelCantor 0 0))) at body
 rw [modelCantor_zero,add_zero] at body
 have hy:=unpair_restoreY ρ 0 0 (modelUnpairLeft n) (modelUnpairRight n)
 rw [zero_add] at hy
 have hx:=unpair_restoreX ρ (modelUnpairRight n) 0 (modelUnpairLeft n) 0
 rw [zero_add] at hx
 exact nativeReaches_trans body (nativeReaches_trans hy hx)
end ZF209.ResidualSource
end

section
/-! unit: ModelNativeFetchSteps (from ProofSources/ModelNativeFetchSteps.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeFetch
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def fetchState (ρ:Nat→M) (pc n l x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,l,ρ 2,ρ 3,ρ 4,ρ 5,n,ρ 7,x]⟩
lemma fetch_step25_zero (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 25 n 0 x) (fetchState ρ 27 n 0 x) := by
 refine ⟨25,by decide,by simp [fetchState],.dec 1 27 26,by decide,?_⟩
 simp [NativeSource.execute,fetchState,registerIndex]
lemma fetch_step25_dec (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 25 n (l+1) x) (fetchState ρ 26 n l x) := by
 refine ⟨25,by decide,by simp [fetchState],.dec 1 27 26,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (fetchState ρ 25 n (l+1) x).registers (registerIndex 1)≠0 from by change l+1≠0; simp)]
 change some ⟨(26:M),fun j=>if j.val=1 then modelPredecessor ((fetchState ρ 25 n (l+1) x).registers j) else (fetchState ρ 25 n (l+1) x).registers j⟩=some (fetchState ρ 26 n l x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [fetchState,modelPredecessor_succ]
lemma fetch_step26_jump (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 26 n l x) (fetchState ρ 34 n l x) := by
 refine ⟨26,by decide,by simp [fetchState],.jump 34,by decide,?_⟩
 simp [NativeSource.execute,fetchState,registerIndex]
lemma fetch_step27_zero (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 27 0 l x) (fetchState ρ 31 0 l x) := by
 refine ⟨27,by decide,by simp [fetchState],.dec 6 31 28,by decide,?_⟩
 simp [NativeSource.execute,fetchState,registerIndex]
lemma fetch_step27_dec (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 27 (n+1) l x) (fetchState ρ 28 n l x) := by
 refine ⟨27,by decide,by simp [fetchState],.dec 6 31 28,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (fetchState ρ 27 (n+1) l x).registers (registerIndex 6)≠0 from by change n+1≠0; simp)]
 change some ⟨(28:M),fun j=>if j.val=6 then modelPredecessor ((fetchState ρ 27 (n+1) l x).registers j) else (fetchState ρ 27 (n+1) l x).registers j⟩=some (fetchState ρ 28 n l x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [fetchState,modelPredecessor_succ]
lemma fetch_step28_inc (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 28 n l x) (fetchState ρ 29 n (l+1) x) := by
 refine ⟨28,by decide,by simp [fetchState],.inc 1 29,by decide,?_⟩
 simp only [NativeSource.execute,fetchState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [fetchState,modelPredecessor_succ]
lemma fetch_step29_inc (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 29 n l x) (fetchState ρ 30 n l (x+1)) := by
 refine ⟨29,by decide,by simp [fetchState],.inc 8 30,by decide,?_⟩
 simp only [NativeSource.execute,fetchState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [fetchState,modelPredecessor_succ]
lemma fetch_step30_jump (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 30 n l x) (fetchState ρ 27 n l x) := by
 refine ⟨30,by decide,by simp [fetchState],.jump 27,by decide,?_⟩
 simp [NativeSource.execute,fetchState,registerIndex]
lemma fetch_step31_inc (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 31 n l x) (fetchState ρ 32 (n+1) l x) := by
 refine ⟨31,by decide,by simp [fetchState],.inc 6 32,by decide,?_⟩
 simp only [NativeSource.execute,fetchState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [fetchState,modelPredecessor_succ]
lemma fetch_step32_zero (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 32 n l 0) (fetchState ρ 34 n l 0) := by
 refine ⟨32,by decide,by simp [fetchState],.dec 8 34 33,by decide,?_⟩
 simp [NativeSource.execute,fetchState,registerIndex]
lemma fetch_step32_dec (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 32 n l (x+1)) (fetchState ρ 33 n l x) := by
 refine ⟨32,by decide,by simp [fetchState],.dec 8 34 33,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (fetchState ρ 32 n l (x+1)).registers (registerIndex 8)≠0 from by change x+1≠0; simp)]
 change some ⟨(33:M),fun j=>if j.val=8 then modelPredecessor ((fetchState ρ 32 n l (x+1)).registers j) else (fetchState ρ 32 n l (x+1)).registers j⟩=some (fetchState ρ 33 n l x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [fetchState,modelPredecessor_succ]
lemma fetch_step33_jump (ρ:Nat→M) (n l x:M) : programStep (fetchState ρ 33 n l x) (fetchState ρ 31 n l x) := by
 refine ⟨33,by decide,by simp [fetchState],.jump 31,by decide,?_⟩
 simp [NativeSource.execute,fetchState,registerIndex]
end ZF209.NativeFetch
end

section
/-! unit: ModelNativeGuardSteps (from ProofSources/ModelNativeGuardSteps.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeGuard
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def guardState (ρ:Nat→M) (pc h x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4,ρ 5,ρ 6,h,x]⟩
lemma step0_zero (ρ:Nat→M) (h x:M) : programStep (guardState ρ 0 0 x) (guardState ρ 4 0 x) := by
 refine ⟨0,by decide,by simp [guardState],.dec 7 4 1,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step0_dec (ρ:Nat→M) (h x:M) : programStep (guardState ρ 0 (h+1) x) (guardState ρ 1 h x) := by
 refine ⟨0,by decide,by simp [guardState],.dec 7 4 1,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (guardState ρ 0 (h+1) x).registers (registerIndex 7)≠0 from by change h+1≠0; simp)]
 try simp only [Nat.cast_one,Nat.cast_zero]
 change some ⟨(1:M),fun j=>if j.val=7 then modelPredecessor ((guardState ρ 0 (h+1) x).registers j) else (guardState ρ 0 (h+1) x).registers j⟩=some (guardState ρ 1 h x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [guardState,modelPredecessor_succ]
lemma step1_zero (ρ:Nat→M) (h x:M) : programStep (guardState ρ 1 h 0) (guardState ρ 3 h 0) := by
 refine ⟨1,by decide,by simp [guardState],.dec 8 3 2,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step1_dec (ρ:Nat→M) (h x:M) : programStep (guardState ρ 1 h (x+1)) (guardState ρ 2 h x) := by
 refine ⟨1,by decide,by simp [guardState],.dec 8 3 2,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (guardState ρ 1 h (x+1)).registers (registerIndex 8)≠0 from by change x+1≠0; simp)]
 try simp only [Nat.cast_one,Nat.cast_zero]
 change some ⟨(2:M),fun j=>if j.val=8 then modelPredecessor ((guardState ρ 1 h (x+1)).registers j) else (guardState ρ 1 h (x+1)).registers j⟩=some (guardState ρ 2 h x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [guardState,modelPredecessor_succ]
lemma step2 (ρ:Nat→M) (h x:M) : programStep (guardState ρ 2 h x) (guardState ρ 0 h x) := by
 refine ⟨2,by decide,by simp [guardState],.jump 0,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step3 (ρ:Nat→M) (h x:M) : programStep (guardState ρ 3 h x) (guardState ρ 5 h x) := by
 refine ⟨3,by decide,by simp [guardState],.jump 5,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step4_zero (ρ:Nat→M) (h x:M) : programStep (guardState ρ 4 h 0) (guardState ρ 10 h 0) := by
 refine ⟨4,by decide,by simp [guardState],.dec 8 10 5,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step4_dec (ρ:Nat→M) (h x:M) : programStep (guardState ρ 4 h (x+1)) (guardState ρ 5 h x) := by
 refine ⟨4,by decide,by simp [guardState],.dec 8 10 5,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (guardState ρ 4 h (x+1)).registers (registerIndex 8)≠0 from by change x+1≠0; simp)]
 try simp only [Nat.cast_one,Nat.cast_zero]
 change some ⟨(5:M),fun j=>if j.val=8 then modelPredecessor ((guardState ρ 4 h (x+1)).registers j) else (guardState ρ 4 h (x+1)).registers j⟩=some (guardState ρ 5 h x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [guardState,modelPredecessor_succ]
lemma step5_zero (ρ:Nat→M) (h x:M) : programStep (guardState ρ 5 0 x) (guardState ρ 7 0 x) := by
 refine ⟨5,by decide,by simp [guardState],.dec 7 7 6,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step5_dec (ρ:Nat→M) (h x:M) : programStep (guardState ρ 5 (h+1) x) (guardState ρ 6 h x) := by
 refine ⟨5,by decide,by simp [guardState],.dec 7 7 6,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (guardState ρ 5 (h+1) x).registers (registerIndex 7)≠0 from by change h+1≠0; simp)]
 try simp only [Nat.cast_one,Nat.cast_zero]
 change some ⟨(6:M),fun j=>if j.val=7 then modelPredecessor ((guardState ρ 5 (h+1) x).registers j) else (guardState ρ 5 (h+1) x).registers j⟩=some (guardState ρ 6 h x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [guardState,modelPredecessor_succ]
lemma step6 (ρ:Nat→M) (h x:M) : programStep (guardState ρ 6 h x) (guardState ρ 5 h x) := by
 refine ⟨6,by decide,by simp [guardState],.jump 5,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step7_zero (ρ:Nat→M) (h x:M) : programStep (guardState ρ 7 h 0) (guardState ρ 9 h 0) := by
 refine ⟨7,by decide,by simp [guardState],.dec 8 9 8,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step7_dec (ρ:Nat→M) (h x:M) : programStep (guardState ρ 7 h (x+1)) (guardState ρ 8 h x) := by
 refine ⟨7,by decide,by simp [guardState],.dec 8 9 8,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (guardState ρ 7 h (x+1)).registers (registerIndex 8)≠0 from by change x+1≠0; simp)]
 try simp only [Nat.cast_one,Nat.cast_zero]
 change some ⟨(8:M),fun j=>if j.val=8 then modelPredecessor ((guardState ρ 7 h (x+1)).registers j) else (guardState ρ 7 h (x+1)).registers j⟩=some (guardState ρ 8 h x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [guardState,modelPredecessor_succ]
lemma step8 (ρ:Nat→M) (h x:M) : programStep (guardState ρ 8 h x) (guardState ρ 5 h x) := by
 refine ⟨8,by decide,by simp [guardState],.jump 5,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]
lemma step9 (ρ:Nat→M) (h x:M) : programStep (guardState ρ 9 h x) (guardState ρ 11 h x) := by
 refine ⟨9,by decide,by simp [guardState],.jump 11,by decide,?_⟩
 simp [NativeSource.execute,guardState,registerIndex]

end ZF209.NativeGuard
end

section
/-! unit: ModelNativeGuardFormula (from ProofSources/ModelNativeGuardFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeGuard
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def guardReachesFormula : ArithmeticSemiformula Nat 6 :=
 (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((Semiterm.fvar 5) :> ((Semiterm.fvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> (![])))))))))))))))))))))
lemma guardReachesFormula_eval (ρ:Nat→M) (pc h x q i j:M) :
 guardReachesFormula.Eval ![pc,h,x,q,i,j] ρ ↔ nativeReaches (guardState ρ pc h x) (guardState ρ q i j) := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext k; have hk:k=0:=Subsingleton.elim _ _; subst k; rfl
 simp [guardReachesFormula,nativeReaches,guardState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval]
def clearX (ρ:Nat→M) (x:M) : Prop := nativeReaches (guardState ρ 7 0 x) (guardState ρ 11 0 0)
def clearH (ρ:Nat→M) (h:M) : Prop := ∀x:M,nativeReaches (guardState ρ 5 h x) (guardState ρ 11 0 0)
def guardResult (ρ:Nat→M) (h:M) : Prop := ∀x:M,
 (h=x → nativeReaches (guardState ρ 0 h x) (guardState ρ 10 0 0)) ∧
 (h≠x → nativeReaches (guardState ρ 0 h x) (guardState ρ 11 0 0))
noncomputable def clearXFormula : ArithmeticSemiformula Nat 1 := (guardReachesFormula ⇜ ((FFL.FirstOrder.Semiterm.numeral 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 11) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))))
noncomputable def clearHFormula : ArithmeticSemiformula Nat 1 := (∀¹ (guardReachesFormula ⇜ ((FFL.FirstOrder.Semiterm.numeral 5) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 11) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))))))))
noncomputable def guardResultFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 0)]) (guardReachesFormula ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 10) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 0)])) (guardReachesFormula ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 11) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))))))))))
noncomputable def clearX_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>clearX ρ (v 0)) := by
 refine ⟨clearXFormula,?_⟩
 intro v
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext k; have hk:k=0:=Subsingleton.elim _ _; subst k; rfl
 simp [clearXFormula,clearX,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,Matrix.empty_eq,guardReachesFormula_eval,numeral_eq_natCast]
 try rfl
noncomputable def clearH_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>clearH ρ (v 0)) := by
 refine ⟨clearHFormula,?_⟩
 intro v
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext k; have hk:k=0:=Subsingleton.elim _ _; subst k; rfl
 simp [clearHFormula,clearH,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,Matrix.empty_eq,guardReachesFormula_eval,numeral_eq_natCast]
 try rfl
noncomputable def guardResult_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>guardResult ρ (v 0)) := by
 refine ⟨guardResultFormula,?_⟩
 intro v
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext k; have hk:k=0:=Subsingleton.elim _ _; subst k; rfl
 simp [guardResultFormula,guardResult,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,Matrix.empty_eq,guardReachesFormula_eval,numeral_eq_natCast]
 try rfl
end ZF209.NativeGuard
end


