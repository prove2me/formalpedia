-- Prove2me | Definitions.hex_89.hex_eb.Def_ZF209Chunk56_g2u
-- name    : ZF209Chunk56_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:57:01.537983+00:00
-- url     : https://prove2.me/theorems/89eb21c9-4a46-5449-b765-ebe35d67b9e9
-- title:
--   ZF209Chunk56_g2u
-- statement:
--   ZF209Chunk56_g2u is the next chunk of the ZF209 development, importing only the published server chain AesopInit+47r2_g2u+48_g2u+49_g2u+50_g2u+51_g2u+52_g2u+53_g2u+54_g2u+55_g2u+Std. It continues the canonical 56 body with the envelope repointed to the published server modules.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Definitions.hex_23.hex_b4.Def_ZF209Chunk51_g2u
public import Definitions.hex_50.hex_44.Def_ZF209Chunk52_g2u
public import Definitions.hex_b4.hex_d1.Def_ZF209Chunk53_g2u
public import Definitions.hex_96.hex_3b.Def_ZF209Chunk54_g2u
public import Definitions.hex_b0.hex_e3.Def_ZF209Chunk55_g2u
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
/-! unit: ModelNativeFreshFetch (from ProofSources/ModelNativeFreshFetch.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.NativeFetch ZF209.ModelCommands ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem fresh_fetch_coded_command (c:Command M) (tail:M) (s:Store M) :
 nativeReaches (commandState 25 (commandCode c tail) 0 0 s) (bodyEntry c (commandCode c tail+1) tail s) := by
 have ht:=native_fetch_dispatch (commandFrame s) (commandCode c tail) 0
 simp only [if_pos rfl] at ht
 have hp0:modelPredecessor (0:M)=0 := by
  symm; apply (predecessorGraph_value _ _).mp
  exact (predecessorGraph_eval _ _).mpr (Or.inl ⟨rfl,rfl⟩)
 cases c with
 | shift => simpa [fetchStart,fetchState,cleanFrame,commandFrame,commandState,commandEntry,bodyEntry,commandCode,
    modelUnpairLeft_pair,modelUnpairRight_pair,dispatchTarget,hp0] using ht
 | mp x =>
   have hp1:modelPredecessor (1:M)=0:=by simpa only [zero_add] using modelPredecessor_succ (0:M)
   simpa [fetchStart,fetchState,cleanFrame,commandFrame,commandState,commandEntry,bodyEntry,commandCode,
    modelUnpairLeft_pair,modelUnpairRight_pair,dispatchTarget,hp0,hp1] using ht
 | ax a x y =>
   have h0:a+2≠(0:M):=ne_of_gt (lt_of_lt_of_le (by norm_num : (0:M)<2) (le_add_self))
   have h1:a+2≠(1:M):=ne_of_gt (lt_of_lt_of_le (by norm_num : (1:M)<2) (le_add_self))
   have he:a+2=(a+1)+1:=by rw [add_assoc]; norm_num
   simpa [fetchStart,fetchState,cleanFrame,commandFrame,commandState,commandEntry,bodyEntry,commandCode,
    modelUnpairLeft_pair,modelUnpairRight_pair,dispatchTarget,h0,h1,he,modelPredecessor_succ] using ht
lemma fresh_first_step (hc:successBodyContract (M:=M)) (candidate:M) (s:Store M) {after:M}
 (hs:codedCommandStep (commandCfgCode (candidate+1) s) after) :
 nativeReaches (commandState 25 candidate 0 0 s) (liftState (candidate+1) after) := by
 obtain ⟨c,tail,old,out,hb,rfl,he⟩:=hs
 have hp:=congrArg modelUnpairLeft hb
 have hv:=congrArg modelUnpairRight hb
 simp only [commandCfgCode,modelUnpairLeft_pair,modelUnpairRight_pair] at hp hv
 have hn:candidate=commandCode c tail:=add_right_cancel hp
 have hstore:s=old:=storeCode_injective hv
 subst old
 rw [hn,liftState_cfg]
 exact nativeReaches_trans (fresh_fetch_coded_command c tail s) (hc c _ tail s out he)
end ZF209.NativeCommands
end

section
/-! unit: ModelNativeFreshHistory (from ProofSources/ModelNativeFreshHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.ModelCommands ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano ModelOperationalConcat
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def firstRunSimulation (n initial:M) (start:State M) (code:M) : Prop := runHistory initial code →
 modelListHead code=initial ∨ nativeReaches start (liftState n (modelListHead code))
noncomputable def firstRunFormula : ArithmeticSemiformula Nat 1 :=
 (@HArrow.hArrow _ _ _ Arrow.instHArrow (runFormula ⇜ ((Semiterm.fvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (Semiterm.fvar 1)]) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (liftStateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (listHeadGraph ⇜ ((Semiterm.fvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))
lemma firstRunFormula_eval (n initial:M) (start:State M) (code:M) :
 firstRunFormula.Eval ![code] (fun i=>if i=0 then n else if i=1 then initial else stateCode start) ↔
 firstRunSimulation n initial start code := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [firstRunFormula,firstRunSimulation,nativeReaches,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,runFormula_eval,nativeRunFormula_eval,
 ruleHead_defined.iff,liftStateGraph_eval,eq_comm]
noncomputable def firstRun_certificate (n initial:M) (start:State M) :
 FormulaCertificate (fun i=>if i=0 then n else if i=1 then initial else stateCode start) 1
 (fun v=>firstRunSimulation n initial start (v 0)) := by
 refine ⟨firstRunFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv];exact (firstRunFormula_eval n initial start (v 0)).symm
theorem fresh_history_native (hc:successBodyContract (M:=M)) (candidate:M) (s:Store M) :
 ∀code:M,firstRunSimulation (candidate+1) (commandCfgCode (candidate+1) s)
 (commandState 25 candidate 0 0 s) code := by
 apply (firstRun_certificate (candidate+1) (commandCfgCode (candidate+1) s) (commandState 25 candidate 0 0 s)).orderInduction
 intro code ih
 change firstRunSimulation _ _ _ code
 intro hr
 have hp:0<code:=pos_iff_ne_zero.mpr hr.1
 have he:code=modelListCons (modelListHead code) (modelListTail code):=(modelList_reconstruct code hp).symm
 have ht:=modelListTail_lt code hp
 rw [he] at hr ⊢
 simp only [modelListHead_cons]
 by_cases hz:modelListTail code=0
 · rw [hz] at hr
   have hstep:=(modelTrace_cons (runEdge _) (modelListHead code) 0).mp hr.2
   exact Or.inl (by simpa [runEdge] using hstep.2)
 · obtain ⟨hprev,hstep⟩ := (runHistory_cons_nonempty _ _ _ hz).mp hr
   rcases ih _ ht hprev with hfirst|hprefix
   · apply Or.inr
     change modelListHead (modelListTail code)=commandCfgCode (candidate+1) s at hfirst
     rw [hfirst] at hstep
     exact fresh_first_step hc candidate s hstep
   · exact Or.inr (nativeReaches_trans hprefix (codedStep_native hc (candidate+1) hstep))
end ZF209.NativeCommands
end

section
/-! unit: ModelRootedRelationHistory (from ProofSources/ModelRootedRelationHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelScheduler
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def rootedEdge (R:M→M→Prop) (initial next tail:M) : Prop :=
 (tail=0 ∧ next=initial) ∨ (tail≠0 ∧ R (modelListHead tail) next)
def rooted (R:M→M→Prop) (initial code:M) : Prop := code≠0 ∧ modelTrace (rootedEdge R initial) code
def rootedFormula (rel:ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 4)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (rel ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))))))))))))))))
lemma rootedFormula_eval (rel:ArithmeticSemiformula Nat 2) (ρ:Nat→M) (R:M→M→Prop)
 (hr:∀a b,rel.Eval ![a,b] ρ ↔ R a b) (initial code:M) :
 (rootedFormula rel).Eval ![initial,code] ρ ↔ rooted R initial code := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [rootedFormula,rooted,rootedEdge,modelTrace,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,tailIterationGraph_defined.iff,
 ruleHead_defined.iff,ruleTail_defined.iff,hr,eq_comm]
lemma rooted_singleton (R:M→M→Prop) (initial:M) : rooted R initial (modelListCons initial 0) := by
 constructor
 · unfold modelListCons; simp
 · rw [modelTrace_cons]; exact ⟨modelTrace_zero _,Or.inl ⟨rfl,rfl⟩⟩
lemma rooted_extend (R:M→M→Prop) {initial code next:M} (h:rooted R initial code)
 (hs:R (modelListHead code) next) : rooted R initial (modelListCons next code) := by
 constructor
 · unfold modelListCons; simp
 · rw [modelTrace_cons]; exact ⟨h.2,Or.inr ⟨h.1,hs⟩⟩
end ZF209.ModelScheduler
end

section
/-! unit: ModelCandidateSummary (from ProofSources/ModelCandidateSummary.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelScheduler
open ZFR.ArithmeticRepresentation ZF209.ModelCommands
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- An edge contains a genuine command-history witness, preserving the whole
returned store. This is a scheduler summary, not a native instruction step. -/
def candidateStep (before after:M) : Prop := ∃n s out hist:M,
 before=modelCantor n s ∧ after=modelCantor (n+1) out ∧
 runHistory (modelCantor (n+1) s) hist ∧ modelListHead hist=modelCantor 0 out
def candidateHalt (state:M) : Prop := ∃n s hist:M,
 state=modelCantor n s ∧ runHistory (modelCantor (n+1) s) hist ∧ haltAt (modelListHead hist)
noncomputable def candidateStepFormula : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (runFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))))))))))))))
noncomputable def candidateHaltFormula : ArithmeticSemiformula Nat 1 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (runFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (haltFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))
lemma candidateStepFormula_eval (ρ:Nat→M) (a b:M) :
 candidateStepFormula.Eval ![a,b] ρ ↔ candidateStep a b := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [candidateStepFormula,candidateStep,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,hc,runFormula_eval,ruleHead_defined.iff,eq_comm]
lemma candidateHaltFormula_eval (ρ:Nat→M) (a:M) :
 candidateHaltFormula.Eval ![a] ρ ↔ candidateHalt a := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [candidateHaltFormula,candidateHalt,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,hc,runFormula_eval,ruleHead_defined.iff,haltFormula_eval]
lemma storeCode_decode (s:M) : storeCode (storeDecode s)=s := by
 simp only [storeCode,storeDecode,modelUnpair_reconstruct]
lemma candidate_totality (n s:M) : candidateHalt (modelCantor n s) ∨
 ∃out:M,candidateStep (modelCantor n s) (modelCantor (n+1) out) := by
 let initial:=modelCantor (n+1) s
 have hi:initial=commandCfgCode (n+1) (storeDecode s) := by
  simp only [initial,commandCfgCode,storeCode_decode]
 obtain ⟨hist,hr,hh⟩ := command_totality (n+1) (storeDecode s) initial (modelListCons initial 0)
  (runHistory_singleton initial) (by rw [modelListHead_cons];exact hi)
 rcases hh with hhalt|⟨out,hout⟩
 · exact Or.inl ⟨n,s,hist,rfl,hr,hhalt⟩
 · exact Or.inr ⟨storeCode out,n,s,storeCode out,hist,rfl,rfl,hr,hout⟩
end ZF209.ModelScheduler
end

section
/-! unit: ModelNativeCandidateOutcome (from ProofSources/ModelNativeCandidateOutcome.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.ModelCommands ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma candidate_run_success (hc:successBodyContract (M:=M)) (candidate:M) (s out:Store M) (hist:M)
 (hr:runHistory (commandCfgCode (candidate+1) s) hist)
 (he:modelListHead hist=commandCfgCode 0 out) :
 nativeReaches (commandState 25 candidate 0 0 s) (commandState 25 (candidate+1) 0 0 out) := by
 rcases fresh_history_native hc candidate s hist hr with hfirst|hprefix
 · have hpc:=congrArg modelUnpairLeft (he.symm.trans hfirst)
   simp only [commandCfgCode,modelUnpairLeft_pair] at hpc
   exact False.elim ((by simp : (0:M)≠candidate+1) hpc)
 · simpa only [he,liftState_cfg] using hprefix
lemma coded_halt_native (n code:M) (hh:haltAt code) :
 ∃stop:State M,stop.pc=10 ∧ nativeReaches (liftState n code) stop := by
 obtain ⟨tail,s,rfl,he⟩:=hh
 refine ⟨shiftStop n tail s,rfl,?_⟩
 rw [liftState_cfg]
 exact nativeReaches_trans (fetch_coded_command .shift n tail s) (shift_body_halt n tail s he)
lemma fresh_halt_native (candidate:M) (s:Store M) (hh:haltAt (commandCfgCode (candidate+1) s)) :
 ∃stop:State M,stop.pc=10 ∧ nativeReaches (commandState 25 candidate 0 0 s) stop := by
 obtain ⟨tail,old,hb,he⟩:=hh
 have hp:=congrArg modelUnpairLeft hb
 have hv:=congrArg modelUnpairRight hb
 simp only [commandCfgCode,modelUnpairLeft_pair,modelUnpairRight_pair] at hp hv
 have hn:candidate=commandCode .shift tail:=add_right_cancel hp
 have hstore:s=old:=storeCode_injective hv
 subst old
 rw [hn]
 exact ⟨shiftStop (commandCode .shift tail+1) tail s,rfl,
  nativeReaches_trans (fresh_fetch_coded_command .shift tail s) (shift_body_halt _ _ _ he)⟩
lemma candidate_run_halt (hc:successBodyContract (M:=M)) (candidate:M) (s:Store M) (hist:M)
 (hr:runHistory (commandCfgCode (candidate+1) s) hist) (hh:haltAt (modelListHead hist)) :
 ∃stop:State M,stop.pc=10 ∧ nativeReaches (commandState 25 candidate 0 0 s) stop := by
 rcases fresh_history_native hc candidate s hist hr with hfirst|hprefix
 · rw [hfirst] at hh
   exact fresh_halt_native candidate s hh
 · obtain ⟨stop,hpc,hs⟩:=coded_halt_native (candidate+1) _ hh
   exact ⟨stop,hpc,nativeReaches_trans hprefix hs⟩
end ZF209.NativeCommands
end

section
/-! unit: ModelSchedulerCoverage (from ProofSources/ModelSchedulerCoverage.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelScheduler
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def reaches (initial state:M) : Prop := ∃hist:M,rooted candidateStep initial hist ∧ modelListHead hist=state
def halts (initial:M) : Prop := ∃state:M,reaches initial state ∧ candidateHalt state
noncomputable def reachesFormula : ArithmeticSemiformula Nat 2 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((rootedFormula candidateStepFormula) ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
noncomputable def haltsFormula : ArithmeticSemiformula Nat 1 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (reachesFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (candidateHaltFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))
lemma reachesFormula_eval (ρ:Nat→M) (initial state:M) :
 reachesFormula.Eval ![initial,state] ρ ↔ reaches initial state := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 have hr (a b:M) := rootedFormula_eval candidateStepFormula ρ candidateStep (candidateStepFormula_eval ρ) a b
 simp [reachesFormula,reaches,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,hr,ruleHead_defined.iff,eq_comm]
lemma haltsFormula_eval (ρ:Nat→M) (initial:M) : haltsFormula.Eval ![initial] ρ ↔ halts initial := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [haltsFormula,halts,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,
 reachesFormula_eval,candidateHaltFormula_eval]
def progress (start initial n:M) : Prop := halts initial ∨ ∃s:M,reaches initial (modelCantor (start+n) s)
noncomputable def progressFormula : ArithmeticSemiformula Nat 1 :=
 (@HVee.hVee _ _ _ Vee.instHVee (haltsFormula ⇜ ((Semiterm.fvar 1) :> (![]))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (FFL.FirstOrder.Semiterm.bvar 2)]) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (reachesFormula ⇜ ((Semiterm.fvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))
lemma progressFormula_eval (ρ:Nat→M) (n:M) :
 progressFormula.Eval ![n] ρ ↔ progress (ρ 0) (ρ 1) n := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [progressFormula,progress,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,hc,reachesFormula_eval,haltsFormula_eval]
noncomputable def progress_certificate (start initial:M) :
 FormulaCertificate (fun i=>if i=0 then start else initial) 1 (fun v=>progress start initial (v 0)) := by
 refine ⟨progressFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]
 simpa using (progressFormula_eval (fun i=>if i=0 then start else initial) (v 0)).symm
lemma reaches_self (initial:M) : reaches initial initial :=
 ⟨modelListCons initial 0,rooted_singleton _ _,modelListHead_cons _ _⟩
lemma reaches_extend {initial a b:M} (h:reaches initial a) (hs:candidateStep a b) : reaches initial b := by
 obtain ⟨hist,hr,hh⟩ := h
 exact ⟨modelListCons b hist,rooted_extend _ hr (by rw [hh];exact hs),modelListHead_cons _ _⟩
/-- PA induction over candidate count, retaining each returned store exactly.
The trace is of candidate summaries backed by command histories, not native steps. -/
theorem scheduler_progress (start store:M) : ∀n:M,progress start (modelCantor start store) n := by
 apply (progress_certificate start (modelCantor start store)).induction
 · change progress start (modelCantor start store) 0
   exact Or.inr ⟨store,by simpa only [add_zero] using reaches_self (modelCantor start store)⟩
 · intro n ih
   change progress start (modelCantor start store) (n+1)
   change progress start (modelCantor start store) n at ih
   rcases ih with hh|⟨s,hr⟩
   · exact Or.inl hh
   · rcases candidate_totality (start+n) s with hh|⟨out,ho⟩
     · exact Or.inl ⟨_,hr,hh⟩
     · exact Or.inr ⟨out,by simpa only [add_assoc] using reaches_extend hr ho⟩
theorem uniform_candidate_covered (start offset store:M)
 (h:∀s:M,candidateHalt (modelCantor (start+offset) s)) : halts (modelCantor start store) := by
 rcases scheduler_progress start store offset with hh|⟨s,hr⟩
 · exact hh
 · exact ⟨_,hr,h s⟩
end ZF209.ModelScheduler
end

section
/-! unit: ModelNativeSummaryStep (from ProofSources/ModelNativeSummaryStep.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.ModelCommands ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def summaryLiftState (code:M) : State M :=
 commandState 25 (modelUnpairLeft code) 0 0 (storeDecode (modelUnpairRight code))
lemma summaryLiftState_pair (n packed:M) : summaryLiftState (modelCantor n packed)=
 commandState 25 n 0 0 (storeDecode packed) := by
 simp only [summaryLiftState,modelUnpairLeft_pair,modelUnpairRight_pair]
noncomputable def summaryLiftGraph : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (cfgFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.numeral 25) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))))))))))))))))))
lemma summaryLiftGraph_eval (ρ:Nat→M) (z code:M) :
 summaryLiftGraph.Eval ![z,code] ρ ↔ z=stateCode (summaryLiftState code) := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [summaryLiftGraph,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,
 Empty.eq_elim,cfgFormula_eval,stateGraph_eval,numeral_eq_natCast]
 constructor
 · rintro ⟨n,t,w,d,h,rfl,hz⟩
   simpa only [summaryLiftState,commandCfgCode,modelUnpairLeft_pair,modelUnpairRight_pair,storeDecode_code,commandState] using hz
 · intro hz
   let s:=storeDecode (modelUnpairRight code)
   refine ⟨modelUnpairLeft code,s.t,s.w,s.d,s.h,(cfg_decode code).symm,?_⟩
   exact hz
lemma summary_step_native (hc:successBodyContract (M:=M)) {before after:M}
 (hs:ModelScheduler.candidateStep before after) : nativeReaches (summaryLiftState before) (summaryLiftState after) := by
 obtain ⟨n,old,out,hist,rfl,rfl,hr,he⟩:=hs
 rw [summaryLiftState_pair,summaryLiftState_pair]
 apply candidate_run_success hc n (storeDecode old) (storeDecode out) hist
 · simpa only [commandCfgCode,ModelScheduler.storeCode_decode] using hr
 · simpa only [commandCfgCode,ModelScheduler.storeCode_decode] using he
lemma summary_halt_native (hc:successBodyContract (M:=M)) {code:M} (hh:ModelScheduler.candidateHalt code) :
 ∃stop:State M,stop.pc=10 ∧ nativeReaches (summaryLiftState code) stop := by
 obtain ⟨n,packed,hist,rfl,hr,he⟩:=hh
 rw [summaryLiftState_pair]
 apply candidate_run_halt hc n (storeDecode packed) hist
 · simpa only [commandCfgCode,ModelScheduler.storeCode_decode] using hr
 · exact he
end ZF209.NativeCommands
end

section
/-! unit: ModelCompilerMacros (from ProofSources/ModelCompilerMacros.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma all_add_ne_one (i a b:M) : t322 i a+b≠1 := by
 rw [modelAll_value]
 intro he
 have hb : (2:M)≤4*modelCantor a i+2+b := by
  have h1 : (2:M)≤4*modelCantor a i+2 := by simp
  exact le_trans h1 (by simp)
 rw [he] at hb
 have hlt:(1:M)<2 := by simp
 exact (not_le_of_gt hlt) hb
lemma add_all_ne_one (i a b:M) : b+t322 i a≠1 := by rw [add_comm]; exact all_add_ne_one _ _ _
lemma modelAX_shift9 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 9 .shift) ⟨t,w,d,h⟩ = some ⟨t322 d h,w,0,t⟩ := by
 have he : ([.ax a x y]++List.replicate 9 (.shift:Command M))=
  ([.ax a x y]++List.replicate 8 .shift)++[.shift] := by rfl
 rw [he,modelCommandsEval_append,modelAX_shift8]
 simp only [Option.bind_some,modelCommandsEval,modelCommandEval,add_all_ne_one,ite_false,
  modelUnpairLeft_pair,modelUnpairRight_pair]
lemma modelAX_shift10 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 10 .shift) ⟨t,w,d,h⟩ =
 some ⟨t,modelUnpairRight w,0,modelUnpairLeft w⟩ := by
 have he : ([.ax a x y]++List.replicate 10 (.shift:Command M))=
  ([.ax a x y]++List.replicate 9 .shift)++[.shift] := by rfl
 rw [he,modelCommandsEval_append,modelAX_shift9]
 simp only [Option.bind_some,modelCommandsEval,modelCommandEval,all_add_ne_one,ite_false]
def modelMPtail (b:M) : List (Command M) := [.shift,.shift,.mp b]++([.ax b 0 0]++List.replicate 10 .shift)
lemma modelMPtail_result (a b w:M) :
 modelCommandsEval (modelMPtail b) ⟨0,modelCantor a (modelCantor (t299 a b) w),0,0⟩=none ∨
 modelCommandsEval (modelMPtail b) ⟨0,modelCantor a (modelCantor (t299 a b) w),0,0⟩=some ⟨b,w,0,0⟩ := by
 have hp:modelCommandsEval [.shift,.shift,.mp b] ⟨0,modelCantor a (modelCantor (t299 a b) w),0,0⟩=
  if a=1 then none else some ⟨b,modelCantor 0 w,b,0⟩ := by
  by_cases ha:a=1 <;> simp [modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,ha]
 by_cases ha:a=1
 · left; rw [modelMPtail,modelCommandsEval_append,hp,if_pos ha]; rfl
 · right; rw [modelMPtail,modelCommandsEval_append,hp,if_neg ha]
   simp only [Option.bind_some,modelAX_shift10,modelUnpairLeft_pair,modelUnpairRight_pair]
noncomputable def modelJ (i:M) : List (Command M) := if i=0 then [] else [.mp i]
lemma modelJ_total (i w:M) : modelCommandsEval (modelJ i) ⟨0,w,0,0⟩=some ⟨0,w,i,0⟩ := by
 by_cases hi:i=0
 · simp [modelJ,hi,modelCommandsEval]
 · have he:t299 (0:M) i≠0 := by
    rw [modelImp_value]
    intro hz
    have heq:4*modelCantor (0:M) i=4*0 := by simpa using hz
    have hp:modelCantor (0:M) i=modelCantor 0 0 := (mul_left_cancel₀ (by norm_num : (4:M)≠0) heq).trans modelCantor_zero.symm
    exact hi (modelCantor_injective hp).2
   simp [modelJ,hi,modelCommandsEval,modelCommandEval,he]
def modelPUSH : List (Command M) := ([.ax 0 0 0]++List.replicate 8 .shift)++[.mp 0]
noncomputable def modelGEN (i:M) : List (Command M) := modelPUSH++(modelJ i++([.shift]++([.ax i 0 0]++List.replicate 9 .shift)))
lemma modelGEN_total (i a w:M) : modelCommandsEval (modelGEN i) ⟨a,w,0,0⟩=some ⟨t322 i a,w,0,0⟩ := by
 rw [modelGEN,modelCommandsEval_append,modelPUSH,modelPUSH_total]
 simp only [Option.bind_some]
 rw [modelCommandsEval_append,modelJ_total]
 simp only [Option.bind_some]
 rw [modelCommandsEval_append]
 simp only [modelCommandsEval,modelCommandEval,add_zero,zero_ne_one,ite_false,modelUnpairLeft_pair,modelUnpairRight_pair,Option.bind_some]
 exact modelAX_shift9 i 0 0 0 w i a
end ZF209.ModelCommands
end

section
/-! unit: ModelSupplyHelpers (from ProofSources/ModelSupplyHelpers.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma modelImp_eq_zero_iff (a b:M) : t299 a b=0 ↔ a=0 ∧ b=0 := by
 rw [modelImp_value]
 constructor
 · intro hz
   have he:4*modelCantor a b=4*0 := by simpa using hz
   exact modelCantor_injective ((mul_left_cancel₀ (by norm_num : (4:M)≠0) he).trans modelCantor_zero.symm)
 · rintro ⟨rfl,rfl⟩; simp [modelCantor_zero]
lemma modelAll_ne_zero (i a:M) : t322 i a≠0 := by
 rw [modelAll_value]
 have hh:(0:M)<4*modelCantor a i+2 := by simp
 exact ne_of_gt hh
noncomputable def modelDISCARD : List (Command M) := [.mp 1]++([.ax 1 0 0]++List.replicate 9 .shift)++[.mp 0]
lemma modelDISCARD_total (t w:M) : modelCommandsEval modelDISCARD ⟨t,w,0,0⟩=some ⟨0,w,0,0⟩ := by
 have hmp:modelCommandsEval [.mp 1] ⟨t,w,0,0⟩=some ⟨0,w,1,0⟩ := by
  simp [modelCommandsEval,modelCommandEval,modelImp_eq_zero_iff]
 rw [modelDISCARD,modelCommandsEval_append,modelCommandsEval_append,hmp]
 simp only [Option.bind_some]
 rw [modelAX_shift9]
 simp only [Option.bind_some,modelCommandsEval,modelCommandEval,add_zero]
 simp [modelImp_eq_zero_iff,modelAll_ne_zero]
def modelPOP : List (Command M) := [.ax 0 0 0]++List.replicate 10 .shift
lemma modelPOP_pair (t x w d h:M) : modelCommandsEval modelPOP ⟨t,modelCantor x w,d,h⟩=some ⟨t,w,0,x⟩ := by
 rw [modelPOP,modelAX_shift10,modelUnpairLeft_pair,modelUnpairRight_pair]
def modelPOPs : Nat → List (Command M)
 | 0=>[]
 | n+1=>modelPOP++modelPOPs n
/-- External finite stack of values; used only for bounded supply macros. -/
lemma modelPOPs_clear (xs:List M) (t w d h:M) :
 modelCommandsEval (modelPOPs (xs.length+1)) ⟨t,(xs++[0]).foldr modelCantor w,d,h⟩=some ⟨t,w,0,0⟩ := by
 induction xs generalizing d h with
 | nil => simp only [List.length_nil,Nat.zero_add,List.nil_append,List.foldr_cons,List.foldr_nil,
   modelPOPs,modelCommandsEval_append,modelPOP_pair,Option.bind_some,modelCommandsEval]
 | cons x xs ih =>
   simp only [List.length_cons,List.cons_append,List.foldr_cons,modelPOPs,modelCommandsEval_append,modelPOP_pair,Option.bind_some]
   simpa only [modelPOPs,modelCommandsEval_append] using ih 0 x
end ZF209.ModelCommands
end

section
/-! unit: ModelAXShift2 (from ProofSources/ModelAXShift2.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma scaffold2 (g x1 x2 x3 x4 x5 x6 r q t w:M) :
 modelCommandsEval (List.replicate 2 (.shift:Command M))
 ⟨4*g,[4*x1,4*x2,4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,0⟩ =
 some ⟨4*x1,[4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,4*x2⟩ := by
 have ez:4*g+0≠(1:M) := by simpa using four_mul_ne_one g
 have e1:(0:M)+4*x1≠1 := by simpa using four_mul_ne_one x1
 have ee (a b:M) : 4*a+4*b≠1 := by rw [←mul_add]; exact four_mul_ne_one _
 simp only [List.replicate_succ,List.replicate_zero,List.foldr_cons,List.foldr_nil,
 modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,ez,e1,ee,ite_false,Option.bind_some]
lemma modelAX_shift2 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 2 .shift) ⟨t,w,d,h⟩ =
 some ⟨t323 a (d+x) (h+y),[t325 a (d+x) (h+y),t326 a (d+x) (h+y),t327 a (d+x) (h+y),t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t324 a (d+x) (h+y)⟩ := by
 rw [modelCommandsEval_append]
 change modelCommandsEval (List.replicate 2 .shift) ⟨gate a (d+x) (h+y),
  (heads a (d+x) (h+y) d h++[t]).foldr modelCantor w,0,0⟩=_
 obtain ⟨g,hg⟩:=gate_multiple a (d+x) (h+y)
 obtain ⟨q1,h1⟩:=h323_multiple a (d+x) (h+y)
 obtain ⟨q2,h2⟩:=h324_multiple a (d+x) (h+y)
 obtain ⟨q3,h3⟩:=h325_multiple a (d+x) (h+y)
 obtain ⟨q4,h4⟩:=h326_multiple a (d+x) (h+y)
 obtain ⟨q5,h5⟩:=h327_multiple a (d+x) (h+y)
 obtain ⟨q6,h6⟩:=h328_multiple a (d+x) (h+y)
 obtain ⟨qr,hr⟩:=h329_multiple a (d+x) (h+y) d
 simpa only [heads,hg,h1,h2,h3,h4,h5,h6,hr,modelAll_value,List.cons_append,List.nil_append] using
  scaffold2 g q1 q2 q3 q4 q5 q6 qr (modelCantor h d) t w
end ZF209.ModelCommands
end


