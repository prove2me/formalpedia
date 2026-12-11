-- Prove2me | Definitions.hex_96.hex_3b.Def_ZF209Chunk54_g2u
-- name    : ZF209Chunk54_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:52:43.400636+00:00
-- url     : https://prove2.me/theorems/963b7465-b656-5ef0-b438-c4e83535f56f
-- title:
--   ZF209Chunk54_g2u
-- statement:
--   ZF209Chunk54_g2u is the next chunk of the ZF209 development, importing only the published server chain AesopInit+47r2_g2u+48_g2u+49_g2u+50_g2u+51_g2u+52_g2u+53_g2u+Std. It continues the canonical 54_g2 body with the envelope repointed to the published server modules.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Definitions.hex_23.hex_b4.Def_ZF209Chunk51_g2u
public import Definitions.hex_50.hex_44.Def_ZF209Chunk52_g2u
public import Definitions.hex_b4.hex_d1.Def_ZF209Chunk53_g2u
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
/-! unit: ModelNativeDispatch (from ProofSources/ModelNativeDispatch.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeFetch
open ZF209.NativeSource ZFR.ArithmeticRepresentation M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def dispatchState (ρ:Nat→M) (pc a:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,ρ 2,ρ 3,a,ρ 5,ρ 6,ρ 7,ρ 8]⟩
lemma dispatch_zero_step (ρ:Nat→M) (pc z p:Nat) (hb:pc<4341) (hc:program pc=some (.dec 4 z p)) :
 programStep (dispatchState ρ (pc:M) 0) (dispatchState ρ (z:M) 0) := by
 refine ⟨pc,hb,rfl,.dec 4 z p,hc,?_⟩
 simp [NativeSource.execute,dispatchState,registerIndex]
lemma dispatch_positive_step (ρ:Nat→M) (pc z p:Nat) (hb:pc<4341) (hc:program pc=some (.dec 4 z p)) (a:M) :
 programStep (dispatchState ρ (pc:M) (a+1)) (dispatchState ρ (p:M) a) := by
 refine ⟨pc,hb,rfl,.dec 4 z p,hc,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (dispatchState ρ (pc:M) (a+1)).registers (registerIndex 4)≠0 from by change a+1≠0; simp)]
 change some ⟨(p:M),fun j=>if j.val=4 then modelPredecessor ((dispatchState ρ (pc:M) (a+1)).registers j) else (dispatchState ρ (pc:M) (a+1)).registers j⟩=some (dispatchState ρ (p:M) a)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh:j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [dispatchState,modelPredecessor_succ]
lemma dispatch_zero (ρ:Nat→M) : nativeReaches (dispatchState ρ 48 0) (dispatchState ρ 4329 0) :=
 nativeReaches_step (dispatch_zero_step ρ 48 4329 49 (by decide) (by decide))
lemma dispatch_one (ρ:Nat→M) : nativeReaches (dispatchState ρ 48 1) (dispatchState ρ 4222 0) := by
 have h:=dispatch_positive_step ρ 48 4329 49 (by decide) (by decide) 0
 simp only [zero_add] at h
 exact nativeReaches_trans (nativeReaches_step h) (nativeReaches_step (dispatch_zero_step ρ 49 4222 50 (by decide) (by decide)))
lemma dispatch_many (ρ:Nat→M) (a:M) : nativeReaches (dispatchState ρ 48 (a+2)) (dispatchState ρ 50 a) := by
 have h:=nativeReaches_trans (nativeReaches_step (dispatch_positive_step ρ 48 4329 49 (by decide) (by decide) (a+1)))
   (nativeReaches_step (dispatch_positive_step ρ 49 4222 50 (by decide) (by decide) a))
 have he:(a+1)+1=a+2 := by rw [add_assoc]; norm_num
 rw [he] at h
 exact h
noncomputable def dispatchTarget (a:M) : M := if a=0 then 4329 else if a=1 then 4222 else 50
theorem native_dispatch (ρ:Nat→M) (a:M) : nativeReaches (dispatchState ρ 48 a)
 (dispatchState ρ (dispatchTarget a) (modelPredecessor (modelPredecessor a))) := by
 have hp0:modelPredecessor (0:M)=0 := by
   symm; apply (predecessorGraph_value _ _).mp
   exact (predecessorGraph_eval _ _).mpr (Or.inl ⟨rfl,rfl⟩)
 by_cases h0:a=0
 · subst a
   simpa only [dispatchTarget,ite_true,hp0] using dispatch_zero ρ
 · obtain ⟨b,hb⟩:=eq_succ_of_pos (pos_iff_ne_zero.mpr h0)
   subst a
   by_cases hb0:b=0
   · subst b
     have hp1:modelPredecessor (1:M)=0 := by simpa only [zero_add] using modelPredecessor_succ (0:M)
     simpa [dispatchTarget,hp1,hp0] using dispatch_one ρ
   · obtain ⟨c,hc⟩:=eq_succ_of_pos (pos_iff_ne_zero.mpr hb0)
     subst b
     have he:(c+1)+1=c+2 := by rw [add_assoc]; norm_num
     have hn:(c+1)+1≠(1:M) := by
       intro hh
       have h:c+1=0 := add_right_cancel (hh.trans (zero_add (1:M)).symm)
       exact (by simp : c+1≠0) h
     rw [modelPredecessor_succ,modelPredecessor_succ]
     unfold dispatchTarget
     rw [if_neg h0,if_neg hn,he]
     exact dispatch_many ρ c
end ZF209.NativeFetch
end

section
/-! unit: ModelNativeFetchDispatch (from ProofSources/ModelNativeFetchDispatch.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeFetch
open ZF209.NativeSource ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def commandEntry (ρ:Nat→M) (n seed:M) : NativeSource.State M :=
 ⟨dispatchTarget (modelUnpairLeft seed),![ρ 0,modelUnpairRight seed,ρ 2,ρ 3,
 modelPredecessor (modelPredecessor (modelUnpairLeft seed)),0,n,ρ 7,0]⟩
lemma selected_dispatch (ρ:Nat→M) (n seed:M) : nativeReaches (fetchSelected ρ n seed) (commandEntry ρ n seed) := by
 let frame:Nat→M:=fun i=>if i=1 then modelUnpairRight seed else if i=5 then 0 else if i=6 then n else if i=8 then 0 else ρ i
 have ht:=native_dispatch frame (modelUnpairLeft seed)
 simpa [dispatchState,fetchSelected,commandEntry,frame] using ht
/-- Literal native25..49 fetch+dispatch, including fresh-candidate increment. -/
theorem native_fetch_dispatch (ρ:Nat→M) (n l:M) : nativeReaches (fetchStart ρ n l)
 (commandEntry ρ (if l=0 then n+1 else n) (if l=0 then n else modelPredecessor l)) :=
 nativeReaches_trans (native_fetch ρ n l) (selected_dispatch ρ _ _)
end ZF209.NativeFetch
end

section
/-! unit: ModelNativeCommandBoundary (from ProofSources/ModelNativeCommandBoundary.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.NativeFetch ZF209.ModelCommands ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def commandState (pc n l a:M) (s:Store M) : NativeSource.State M :=
 ⟨pc,![s.w,l,s.t,s.d,a,0,n,s.h,0]⟩
noncomputable def commandFrame (s:Store M) : Nat→M := fun i=>if i=0 then s.w else if i=2 then s.t else if i=3 then s.d else if i=7 then s.h else 0
noncomputable def bodyEntry (c:Command M) (n tail:M) (s:Store M) : NativeSource.State M :=
 match c with
 | .shift => commandState 4329 n tail 0 s
 | .mp x => commandState 4222 n (modelCantor x tail) 0 s
 | .ax a x y => commandState 50 n (modelCantor y (modelCantor x tail)) a s
/-- Exact front-end parser boundary for the SAME coded command used by the internal compiler.
MP and AX fields remain in L to be consumed by the native command bodies. -/
theorem fetch_coded_command (c:Command M) (n tail:M) (s:Store M) :
 nativeReaches (commandState 25 n (commandCode c tail+1) 0 s) (bodyEntry c n tail s) := by
 have ht:=native_fetch_dispatch (commandFrame s) n (commandCode c tail+1)
 have hn:commandCode c tail+1≠0:=by simp
 rw [if_neg hn,modelPredecessor_succ] at ht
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
end ZF209.NativeCommands
end

section
/-! unit: ModelNativeShiftCommand (from ProofSources/ModelNativeShiftCommand.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.NativeSStage ZF209.NativeGuard ZF209.ModelCommands ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def shiftFrame (n tail:M) (s:Store M) : Nat→M := fun i=>
 if i=0 then s.w else if i=1 then tail else if i=2 then s.h else if i=3 then s.d else if i=6 then n else 0
noncomputable def shiftStop (n tail:M) (s:Store M) : State M :=
 commandState 10 n tail 0 ⟨s.h,s.w,s.d,0⟩
lemma shift_stage_boundary (n tail:M) (s:Store M) :
 nativeReaches (bodyEntry .shift n tail s) (guardState (shiftFrame n tail s) 0 (s.t+s.h) 1) := by
 have h:=native_shift_stage (shiftFrame n tail s) s.t s.h
 simpa [stageState,guardState,shiftFrame,bodyEntry,commandState] using h
lemma shift_body_halt (n tail:M) (s:Store M) (he:s.t+s.h=1) :
 nativeReaches (bodyEntry .shift n tail s) (shiftStop n tail s) := by
 apply nativeReaches_trans (shift_stage_boundary n tail s)
 have h:=native_guard_equal (shiftFrame n tail s) (s.t+s.h) 1 he
 simpa [guardState,shiftStop,commandState,shiftFrame] using h
lemma shift_body_success (n tail:M) (s:Store M) (he:s.t+s.h≠1) :
 nativeReaches (bodyEntry .shift n tail s)
 (commandState 25 n tail 0 ⟨s.h,modelUnpairRight s.w,s.d,modelUnpairLeft s.w⟩) := by
 have guard:=native_guard_unequal (shiftFrame n tail s) (s.t+s.h) 1 he
 have u:=native_unpair (shiftFrame n tail s) s.w
 have u':nativeReaches (guardState (shiftFrame n tail s) 11 0 0)
  (commandState 25 n tail 0 ⟨s.h,modelUnpairRight s.w,s.d,modelUnpairLeft s.w⟩) := by
   simpa [guardState,unpairState,commandState,shiftFrame] using u
 exact nativeReaches_trans (shift_stage_boundary n tail s) (nativeReaches_trans guard u')
/-- Actual native SHIFT body executes the SAME arithmetic command evaluator.
The halt branch reaches literal instruction10, not exhausted scheduler state. -/
theorem native_shift_command (n tail:M) (s:Store M) :
 match modelCommandEval .shift s with
 | none => nativeReaches (bodyEntry .shift n tail s) (shiftStop n tail s)
 | some out => nativeReaches (bodyEntry .shift n tail s) (commandState 25 n tail 0 out) := by
 by_cases he:s.t+s.h=1
 · simpa only [modelCommandEval,if_pos he] using shift_body_halt n tail s he
 · simpa only [modelCommandEval,if_neg he] using shift_body_success n tail s he
end ZF209.NativeCommands
end

section
/-! unit: ModelCommandRun (from ProofSources/ModelCommandRun.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def runEdge (initial next tail:M) : Prop :=
 (tail=0 ∧ next=initial) ∨ (tail≠0 ∧ codedCommandStep (modelListHead tail) next)
def runHistory (initial code:M) : Prop := code≠0 ∧ modelTrace (runEdge initial) code
noncomputable def runFormula : ArithmeticSemiformula Nat 2 :=
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 4)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (commandStepFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))))))))))))))))
lemma runFormula_eval (ρ:Nat→M) (initial code:M) :
 runFormula.Eval ![initial,code] ρ ↔ runHistory initial code := by
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [runFormula,runHistory,runEdge,modelTrace,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,tailIterationGraph_defined.iff,
 ruleHead_defined.iff,ruleTail_defined.iff,commandStepFormula_eval,eq_comm]
lemma runHistory_singleton (initial:M) : runHistory initial (modelListCons initial 0) := by
 constructor
 · unfold modelListCons; simp
 · rw [modelTrace_cons]; exact ⟨modelTrace_zero _,Or.inl ⟨rfl,rfl⟩⟩
lemma runHistory_extend {initial code next:M} (h:runHistory initial code)
 (hs:codedCommandStep (modelListHead code) next) : runHistory initial (modelListCons next code) := by
 constructor
 · unfold modelListCons; simp
 · rw [modelTrace_cons]; exact ⟨h.2,Or.inr ⟨h.1,hs⟩⟩
/-- Halt means executing SHIFT fails; it is not exhausted residual pointer zero. -/
def haltAt (code:M) : Prop := ∃(tail:M) (s:Store M),
 code=commandCfgCode (commandCode .shift tail+1) s ∧ s.t+s.h=1
noncomputable def haltFormula : ArithmeticSemiformula Nat 1 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (storeGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 0)]), (FFL.FirstOrder.Semiterm.numeral 1)])))))))))))
lemma haltFormula_eval (ρ:Nat→M) (code:M) : haltFormula.Eval ![code] ρ ↔ haltAt code := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [haltFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,
 Empty.eq_elim,hc,storeGraph_eval]
 constructor
 · rintro ⟨tail,t,w,d,h,he,hh⟩; exact ⟨tail,⟨t,w,d,h⟩,he,hh⟩
 · rintro ⟨tail,⟨t,w,d,h⟩,he,hh⟩; exact ⟨tail,t,w,d,h,he,hh⟩
end ZF209.ModelCommands
end

section
/-! unit: ModelTraceFormulaCertificate (from ProofSources/ModelTraceFormulaCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def modelTrace_certificate {e : Nat → M} {R : M → M → Prop}
 (rel : FormulaCertificate e 2 (fun v=>R (v 0) (v 1))) :
 FormulaCertificate e 1 (fun v=>modelTrace R (v 0)) := by
 refine ⟨(@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (rel.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))),?_⟩
 intro v
 have hr (a b:M) : rel.formula.Eval ![a,b] e ↔ R a b := (rel.correct ![a,b]).symm
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [hv,modelTrace,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 tailIterationGraph_defined.iff,ruleHead_defined.iff,ruleTail_defined.iff,hr,eq_comm]
theorem tracePredicate_unique_certificate (R : M → M → Prop) (P : M → Prop) (e : Nat → M)
 (rel : FormulaCertificate e 2 (fun v=>R (v 0) (v 1)))
 (cert : FormulaCertificate e 1 (fun v=>P (v 0))) (hr : TracePredicateRecurrences R P) :
 ∀n,P n ↔ modelTrace R n := by
 apply (cert.iffCert (modelTrace_certificate rel)).orderInduction
 intro n ih
 change P n ↔ modelTrace R n
 by_cases hz:n=0
 · subst n; exact iff_of_true hr.zero (modelTrace_zero R)
 · have hp:0<n := pos_iff_ne_zero.mpr hz
   have he:n=modelListCons (modelListHead n) (modelListTail n) := (modelList_reconstruct n hp).symm
   have ht := modelListTail_lt n hp
   rw [he,hr.cons,modelTrace_cons]
   exact and_congr (ih (modelListTail n) ht) Iff.rfl
end ZFR.ArithmeticRepresentation
end

section
/-! unit: LiteralCTraceModelAlignment (from ProofSources/LiteralCTraceModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
attribute [local irreducible] t335 t337 modelTrace modelCRule modelMember
noncomputable def modelCRule_certificate (e : Nat → M) :
 FormulaCertificate e 2 (fun v=>modelCRule (v 0) (v 1)) := by
 let r := literalC209Rules_certificate e
 refine ⟨(∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (r.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))),?_⟩
 intro v
 have hp (k a b:M) := literalPairGraph_eval e k a b
 have hr (k:M) : r.formula.Eval ![k] e ↔ t335 k := (r.correct ![k]).symm
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,hp,hr,
 literalPair_modelCantor,literalCRule_pair]
lemma literalCTrace_zero : t172 (t335 (M:=M)) 0 := by
 simpa only [t28] using p2753 (fun _ : Nat=> (0:M)) t335 (literalC209Rules_certificate _)
lemma literalCTrace_cons (a b:M) : t172 t335 (modelListCons a b) ↔ t172 t335 b ∧ modelCRule a b := by
 have h:=p2754 (fun _ : Nat=>(0:M)) t335 a b (literalC209Rules_certificate _)
 simpa [t3,t2,t0,t1,t16,literalCons_modelListCons,literalPair_modelCantor,literalCRule_pair,iff_iff_implies_and_implies] using h
lemma literalCTrace_modelTrace (n:M) : t172 t335 n ↔ modelTrace modelCRule n :=
 tracePredicate_unique_certificate modelCRule (t172 t335) (fun _=>0)
 (modelCRule_certificate _) (literalTraceValid_certificate (literalC209Rules_certificate _))
 ⟨literalCTrace_zero,literalCTrace_cons⟩ n
lemma literalCDerives_model (p r:M) : t336 p r ↔ modelTrace modelCRule p ∧ modelMember r p := by
 simp only [t336,t173,literalAnd_iff,literalCTrace_modelTrace,literalMember_modelMember]
lemma literalCProvable_model (r:M) : t337 r ↔ ∃p,modelTrace modelCRule p ∧ modelMember r p := by
 simp only [t337,t15,literalExists_iff,literalCDerives_model]
lemma literalCRefutation_model : t338 (M:=M) ↔ ∃p : M,modelTrace modelCRule p ∧ modelMember 1 p := by
 simpa only [t338,t303,t30,t29,t28,zero_add] using literalCProvable_model (M:=M) t303
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelCTraceInduction (from ProofSources/ModelCTraceInduction.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Induction over an internal C proof trace. The compiler invariant must itself
have an actual first-order formula certificate; arbitrary external predicates
are deliberately not admitted. -/
theorem modelCTrace_induction (e : Nat → M) (P : M → Prop)
 (cert : FormulaCertificate e 1 (fun v=>P (v 0)))
 (zero : P 0)
 (step : ∀a b,modelTrace modelCRule b → P b → modelCRule a b → P (modelListCons a b)) :
 ∀n,modelTrace modelCRule n → P n := by
 apply ((modelTrace_certificate (modelCRule_certificate e)).imp cert).orderInduction
 intro n ih
 change modelTrace modelCRule n → P n
 intro hn
 by_cases hz:n=0
 · subst n; exact zero
 · have hp:0<n := pos_iff_ne_zero.mpr hz
   have he:n=modelListCons (modelListHead n) (modelListTail n) := (modelList_reconstruct n hp).symm
   have ht := modelListTail_lt n hp
   rw [he,modelTrace_cons] at hn
   rw [he]
   exact step _ _ hn.1 (ih _ ht hn.1) hn.2
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelCCompilerInvariant (from ProofSources/ModelCCompilerInvariant.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def cleanCfg (pc t w:M) : M := commandCfgCode pc ⟨t,w,0,0⟩
noncomputable def cleanCfgFormula : ArithmeticSemiformula Nat 4 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (storeGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))
lemma cleanCfgFormula_eval (ρ:Nat→M) (z pc t w:M) :
 cleanCfgFormula.Eval ![z,pc,t,w] ρ ↔ z=cleanCfg pc t w := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [hv,cleanCfgFormula,cleanCfg,commandCfgCode,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,hc,storeGraph_eval]
/-- The word is an internal live/exhausted residual pointer. Histories may be
nonstandard in length; all initial top/store values are quantified in the model. -/
def compilable (n:M) : Prop := ∃word:M,∀t w:M,∃hist:M,
 runHistory (cleanCfg word t w) hist ∧
 (haltAt (modelListHead hist) ∨ modelListHead hist=cleanCfg 0 n w)
noncomputable def compilableFormula : ArithmeticSemiformula Nat 1 :=
 (∃¹ (∀¹ (∀¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (cleanCfgFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cleanCfgFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (runFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (haltFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 0)])))))))))))))
lemma compilableFormula_eval (ρ:Nat→M) (n:M) :
 compilableFormula.Eval ![n] ρ ↔ compilable n := by
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [compilableFormula,compilable,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,cleanCfgFormula_eval,
 ruleHead_defined.iff,runFormula_eval,haltFormula_eval]
def compilerInvariant (p:M) : Prop := ∀r:M,modelMember r p → compilable r
noncomputable def compilerInvariantFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (memberFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (compilableFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))
lemma compilerInvariantFormula_eval (ρ:Nat→M) (p:M) :
 compilerInvariantFormula.Eval ![p] ρ ↔ compilerInvariant p := by
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [compilerInvariantFormula,compilerInvariant,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,ruleMember_defined.iff,compilableFormula_eval]
noncomputable def compilerInvariant_certificate (ρ:Nat→M) :
 FormulaCertificate ρ 1 (fun v=>compilerInvariant (v 0)) := by
 refine ⟨compilerInvariantFormula,?_⟩
 intro v
 have hv : v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (compilerInvariantFormula_eval ρ (v 0)).symm
lemma compilerInvariant_zero : compilerInvariant (0:M) := by
 intro r hr
 have hn : ¬ modelMember r (0:M) := by simp [modelMember,modelMemberCode_zero]
 exact False.elim (hn hr)
/-- This gate exposes, rather than assumes silently, the three concrete compiler
closure obligations still needed for uniform internal compilation. -/
theorem compilerInvariant_of_closures
 (ax : ∀n:M,modelCAxiom n → compilable n)
 (mp : ∀a b:M,compilable a → compilable (t299 a b) → compilable b)
 (gen : ∀i a:M,compilable a → compilable (t322 i a)) :
 ∀p:M,modelTrace modelCRule p → compilerInvariant p := by
 apply modelCTrace_induction (fun _=>0) compilerInvariant (compilerInvariant_certificate _) compilerInvariant_zero
 intro a b _ ih ha r hr
 rcases (modelMember_cons r a b).mp hr with he | hm
 · subst r
   rcases ha with ha | hm | hg
   · exact ax a ha
   · obtain ⟨x,hx,himp⟩ := hm
     exact mp x a (ih x hx) (ih _ himp)
   · obtain ⟨i,x,hx,rfl⟩ := hg
     exact gen i x (ih x hx)
 · exact ih r hm
end ZF209.ModelCommands
end

section
/-! unit: ModelFiniteMacroHistory (from ProofSources/ModelFiniteMacroHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def macroPointer : List (Command M) → M → M
 | [],tail => tail
 | c::cs,tail => commandCode c (macroPointer cs tail)+1
lemma command_failure_halt (c:Command M) (tail:M) (s:Store M)
 (h:modelCommandEval c s=none) : haltAt (commandCfgCode (commandCode c tail+1) s) := by
 cases c with
 | shift =>
   have hs : s.t+s.h=1 := by
    by_contra hn
    simp [modelCommandEval,hn] at h
   exact ⟨tail,s,rfl,hs⟩
 | mp x => simp only [modelCommandEval] at h; split at h <;> contradiction
 | ax a x y => simp [modelCommandEval] at h
/-- Actual internal history for a fixed finite rule, with arbitrary model
parameters and residual continuation. This is not a nonstandard-word compiler. -/
theorem macro_history (cs:List (Command M)) (tail:M) (s:Store M)
 (initial hist:M) (hr:runHistory initial hist)
 (hh:modelListHead hist=commandCfgCode (macroPointer cs tail) s) :
 ∃out:M,runHistory initial out ∧
 match modelCommandsEval cs s with
 | none => haltAt (modelListHead out)
 | some s' => modelListHead out=commandCfgCode tail s' := by
 induction cs generalizing s hist with
 | nil => exact ⟨hist,hr,hh⟩
 | cons c cs ih =>
   cases he:modelCommandEval c s with
   | none =>
     refine ⟨hist,hr,?_⟩
     simp only [modelCommandsEval,he,Option.bind_none]
     rw [hh]
     exact command_failure_halt c (macroPointer cs tail) s he
   | some s' =>
     have hs : codedCommandStep (modelListHead hist) (commandCfgCode (macroPointer cs tail) s') := by
      rw [hh]; exact codedCommandStep_of_eval c (macroPointer cs tail) s s' he
     have hnew := runHistory_extend hr hs
     have hhead : modelListHead (modelListCons (commandCfgCode (macroPointer cs tail) s') hist)=
       commandCfgCode (macroPointer cs tail) s' := modelListHead_cons _ _
     obtain ⟨out,ho,hend⟩ := ih s' _ hnew hhead
     exact ⟨out,ho,by simpa only [modelCommandsEval,he,Option.bind_some] using hend⟩
end ZF209.ModelCommands
end


