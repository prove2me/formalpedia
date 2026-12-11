-- Prove2me | Definitions.hex_b6.hex_9d.Def_ZF209Chunk59mc_g2u
-- name    : ZF209Chunk59mc_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:25:45.820042+00:00
-- url     : https://prove2.me/theorems/b69d5d34-7747-5075-b900-ae494578bccc
-- title:
--   ZF209Chunk59mc_g2u
-- statement:
--   ZF209Chunk59mc_g2u is a chunk of the ZF209 development, importing the published chain through Def_ZF209Chunk59mb_g2u plus Std. It is the third finer recut piece (ModelNativeSummaryHistory) of the burned ZF209Chunk59_g2u body, byte-verbatim unit-boundary slice with the published full-chain envelope. $$\mathrm{module}$$ Formalization Note: Definitions-chunk submission; finer recut per wave6/zf209/report-zf59recut.md (concat ma+mb+mc bodies byte-exact == burned body ba1c19c0 17814B); predecessor in envelope is published Def_ZF209Chunk59mb_g2u (job 613e7b65 PUBLISHED run454 tid 377e6fa8, proving env-floor NOT dominant); maxHeartbeats absent; NEVER repost burned 59_g2u c7cb6add.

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
public import Definitions.hex_89.hex_eb.Def_ZF209Chunk56_g2u
public import Definitions.hex_72.hex_66.Def_ZF209Chunk57_g2u
public import Definitions.hex_97.hex_8a.Def_ZF209Chunk58_g2u
public import Definitions.hex_37.hex_7e.Def_ZF209Chunk59mb_g2u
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
/-! unit: ModelNativeSummaryHistory (from ProofSources/ModelNativeSummaryHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.ModelCommands ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def summarySimulation (initial code:M) : Prop := ModelScheduler.rooted ModelScheduler.candidateStep initial code →
 nativeReaches (summaryLiftState initial) (summaryLiftState (modelListHead code))
noncomputable def summarySimulationFormula : ArithmeticSemiformula Nat 1 :=
 (@HArrow.hArrow _ _ _ Arrow.instHArrow ((ModelScheduler.rootedFormula ModelScheduler.candidateStepFormula) ⇜ ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (summaryLiftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((Semiterm.fvar 0) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (summaryLiftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))
lemma summarySimulationFormula_eval (initial code:M) :
 summarySimulationFormula.Eval ![code] (fun _=>initial) ↔ summarySimulation initial code := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 have hr(a b:M):=(ModelScheduler.rootedFormula_eval ModelScheduler.candidateStepFormula (fun _ : Nat=>initial)
  ModelScheduler.candidateStep (ModelScheduler.candidateStepFormula_eval _) a b)
 simp [summarySimulationFormula,summarySimulation,nativeReaches,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,hr,nativeRunFormula_eval,
 ruleHead_defined.iff,summaryLiftGraph_eval,eq_comm]
noncomputable def summarySimulation_certificate (initial:M) :
 FormulaCertificate (fun _=>initial) 1 (fun v=>summarySimulation initial (v 0)) := by
 refine ⟨summarySimulationFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv];exact (summarySimulationFormula_eval initial (v 0)).symm
theorem summary_history_native (hc:successBodyContract (M:=M)) (initial:M) :
 ∀code:M,summarySimulation initial code := by
 apply (summarySimulation_certificate initial).orderInduction
 intro code ih
 change summarySimulation initial code
 intro hr
 have hp:0<code:=pos_iff_ne_zero.mpr hr.1
 have he:code=modelListCons (modelListHead code) (modelListTail code):=(modelList_reconstruct code hp).symm
 have ht:=modelListTail_lt code hp
 rw [he] at hr ⊢
 simp only [modelListHead_cons]
 have hedge:=(modelTrace_cons (ModelScheduler.rootedEdge ModelScheduler.candidateStep initial)
  (modelListHead code) (modelListTail code)).mp hr.2
 by_cases hz:modelListTail code=0
 · have ha:modelListHead code=initial:=by simpa [ModelScheduler.rootedEdge,hz] using hedge.2
   rw [ha];exact nativeReaches_refl _
 · have prev:ModelScheduler.rooted ModelScheduler.candidateStep initial (modelListTail code):=⟨hz,hedge.1⟩
   have step:ModelScheduler.candidateStep (modelListHead (modelListTail code)) (modelListHead code):=by
    simpa [ModelScheduler.rootedEdge,hz] using hedge.2
   exact nativeReaches_trans (ih _ ht prev) (summary_step_native hc step)
theorem summary_halts_native (hc:successBodyContract (M:=M)) (initial:M) (h:ModelScheduler.halts initial) :
 ∃stop:State M,stop.pc=10 ∧ nativeReaches (summaryLiftState initial) stop := by
 obtain ⟨s,⟨hist,hr,he⟩,hh⟩:=h
 have hs:=summary_history_native hc initial hist hr
 rw [he] at hs
 obtain ⟨stop,hpc,ht⟩:=summary_halt_native hc hh
 exact ⟨stop,hpc,nativeReaches_trans hs ht⟩
/-- Exact internally coded C refutation implies native halt, conditional ONLY on
remaining native successful-command bodies. Not yet physical binary simulation. -/
theorem literalCRefutation_native_halt (hc:successBodyContract (M:=M))
 (h:ZF209.ModelCommands.compilable (1:M)) (store:M) :
 ∃stop:State M,stop.pc=10 ∧ nativeReaches (commandState 25 2 0 0 (storeDecode store)) stop := by
 simpa only [summaryLiftState_pair] using summary_halts_native hc (modelCantor 2 store)
  (literalCRefutation_summary_halts h store)
end ZF209.NativeCommands
end


