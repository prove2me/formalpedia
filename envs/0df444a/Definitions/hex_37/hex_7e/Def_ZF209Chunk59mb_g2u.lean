-- Prove2me | Definitions.hex_37.hex_7e.Def_ZF209Chunk59mb_g2u
-- name    : ZF209Chunk59mb_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:23:05.634246+00:00
-- url     : https://prove2.me/theorems/377e6fa8-ae7b-5c18-a48f-95ed4d3e6a77
-- title:
--   ZF209Chunk59mb_g2u
-- statement:
--   ZF209Chunk59mb_g2u is a chunk of the ZF209 development, importing the published chain through Def_ZF209Chunk59ma_g2u plus Std. It is the second finer recut piece (ModelCMPCompilation, ModelSchedulerCandidateBoundary, ModelCCompilerComplete) of the burned ZF209Chunk59_g2u body, byte-verbatim unit-boundary slice with the published full-chain envelope. $$\mathrm{module}$$ Formalization Note: Definitions-chunk submission; finer recut per wave6/zf209/report-zf59recut.md (concat ma+mb+mc bodies byte-exact == burned body ba1c19c0 17814B); predecessor in envelope is published Def_ZF209Chunk59ma_g2u (job ad7df044 PUBLISHED run452, proving env-floor NOT dominant); maxHeartbeats absent; NEVER repost burned 59_g2u c7cb6add.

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
public import Definitions.hex_bb.hex_de.Def_ZF209Chunk59ma_g2u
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
/-! unit: ModelCMPCompilation (from ProofSources/ModelCMPCompilation.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation ZF209.MM0ModelReplay ModelOperationalConcat
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma push_eval (t w d h:M) : modelCommandsEval modelPUSH ⟨t,w,d,h⟩=
 some ⟨0,modelCantor t w,0,0⟩ := modelPUSH_total t w d h
lemma push_mptail_eval (a b w:M) :
 modelCommandsEval (modelPUSH++modelMPtail b) ⟨a,modelCantor (t299 a b) w,0,0⟩=none ∨
 modelCommandsEval (modelPUSH++modelMPtail b) ⟨a,modelCantor (t299 a b) w,0,0⟩=some ⟨b,w,0,0⟩ := by
 simpa only [modelCommandsEval_append,push_eval,Option.bind_some] using modelMPtail_result a b w
theorem modelMP_compilable (a b:M) (ha:compilable a) (hi:compilable (t299 a b)) : compilable b := by
 obtain ⟨aword,haw⟩ := ha
 obtain ⟨iword,hiw⟩ := hi
 let finish:=macroPointer (modelPUSH++modelMPtail b) (0:M)
 let operand:=programAppend aword finish
 let afterImp:=macroPointer modelPUSH operand
 refine ⟨programAppend iword afterImp,?_⟩
 intro t w
 obtain ⟨ihist,hir,hio⟩ := hiw t w
 obtain ⟨hreb,hend⟩ := rebase_run_result iword afterImp ⟨t,w,0,0⟩ ⟨t299 a b,w,0,0⟩ ihist hir hio
 rcases hend with hhalt|hiend
 · exact ⟨_,hreb,Or.inl hhalt⟩
 · obtain ⟨phist,hpr,hpo⟩ := macro_history modelPUSH operand ⟨t299 a b,w,0,0⟩ _ _ hreb hiend
   have hphead:modelListHead phist=commandCfgCode operand ⟨0,modelCantor (t299 a b) w,0,0⟩ := by
    simpa only [push_eval] using hpo
   obtain ⟨ahist,har,hao⟩ := haw 0 (modelCantor (t299 a b) w)
   obtain ⟨hareb,haend⟩ := rebase_run_result aword finish ⟨0,modelCantor (t299 a b) w,0,0⟩
     ⟨a,modelCantor (t299 a b) w,0,0⟩ ahist har hao
   obtain ⟨joined,hjr,hjh⟩ := command_history_concat _ _ _ phist hareb hpr hphead
   rcases haend with hh|he
   · exact ⟨joined,hjr,Or.inl (by rw [hjh];exact hh)⟩
   · have hjhead:modelListHead joined=commandCfgCode finish ⟨a,modelCantor (t299 a b) w,0,0⟩ := hjh.trans he
     obtain ⟨out,hrun,hout⟩ := macro_history (modelPUSH++modelMPtail b) 0
       ⟨a,modelCantor (t299 a b) w,0,0⟩ _ _ hjr hjhead
     refine ⟨out,hrun,?_⟩
     rcases push_mptail_eval a b w with hf|hf
     · exact Or.inl (by simpa only [hf] using hout)
     · exact Or.inr (by simpa only [hf,cleanCfg] using hout)
end ZF209.ModelCommands
end

section
/-! unit: ModelSchedulerCandidateBoundary (from ProofSources/ModelSchedulerCandidateBoundary.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Fresh scheduler candidate n enters the command interpreter at live pointer
n+1. This is distinct from retained residual pointer zero (candidate exhausted). -/
noncomputable def candidateEntry (n:M) (s:Store M) : M := commandCfgCode (n+1) s
/-- Every AX-prefixed word lies in the actual search range starting at 2,
including arbitrary nonstandard parameters and residual continuations. -/
lemma ax_candidate_bound (a x y tail:M) : 2≤commandCode (.ax a x y) tail := by
 apply le_trans (show (2:M)≤a+2 from le_add_self)
 exact modelCantor_left_le _ _
end ZF209.ModelCommands
end

section
/-! unit: ModelCCompilerComplete (from ProofSources/ModelCCompilerComplete.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation ZF209.MM0ModelReplay ModelOperationalConcat
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem ctrace_compiler (p:M) (h:modelTrace modelCRule p) : compilerInvariant p :=
 compilerInvariant_of_closures modelCAxiom_compilable modelMP_compilable modelGen_compilable p h
/-- An internal C-trace containing the falsity code `1` makes `1` compilable. -/
theorem refutation_compilable (p:M) (hp:modelTrace modelCRule p) (h1:modelMember 1 p) :
 compilable (1:M) := ctrace_compiler p hp 1 h1
/-- A single internally coded AX-first candidate halts from EVERY retained
store; the candidate itself may be nonstandard. -/
theorem literalCRefutation_uniform_candidate (h:compilable (1:M)) :
 ∃candidate:M,2≤candidate ∧ ∀s:Store M,∃hist:M,
 runHistory (candidateEntry candidate s) hist ∧ haltAt (modelListHead hist) := by
 obtain ⟨word,hw⟩ := h
 let stop:=commandCode (Command.shift (M:=M)) 0+1
 let body:=programAppend word stop
 let rest:=macroPointer (List.replicate 8 (Command.shift (M:=M))++[.mp 0]) body
 let candidate:=commandCode (.ax 0 0 0) rest
 refine ⟨candidate,ax_candidate_bound _ _ _ _,?_⟩
 intro s
 let initial:=candidateEntry candidate s
 have hstart:modelListHead (modelListCons initial 0)=commandCfgCode (macroPointer modelPUSH body) s := by
  rw [modelListHead_cons]; rfl
 obtain ⟨phist,hpr,hpo⟩ := macro_history modelPUSH body s initial (modelListCons initial 0)
  (runHistory_singleton _) hstart
 have hphead:modelListHead phist=commandCfgCode body ⟨0,modelCantor s.t s.w,0,0⟩ := by
  cases s; simpa only [push_eval] using hpo
 obtain ⟨hist,hr,ho⟩ := hw 0 (modelCantor s.t s.w)
 obtain ⟨hreb,hend⟩ := rebase_run_result word stop ⟨0,modelCantor s.t s.w,0,0⟩
  ⟨1,modelCantor s.t s.w,0,0⟩ hist hr ho
 obtain ⟨joined,hjr,hjh⟩ := command_history_concat _ _ _ phist hreb hpr hphead
 refine ⟨joined,hjr,?_⟩
 rw [hjh]
 rcases hend with hh|he
 · exact hh
 · rw [he]
   exact ⟨0,⟨1,modelCantor s.t s.w,0,0⟩,rfl,by simp⟩
/-- A compilable falsity code reaches a halting candidate in the retained-store summary
scheduler starting at 2. Native/physical simulation is a separate obligation. -/
theorem literalCRefutation_summary_halts (h:compilable (1:M)) (store:M) :
 ModelScheduler.halts (modelCantor (2:M) store) := by
 obtain ⟨candidate,hbound,huniform⟩ := literalCRefutation_uniform_candidate h
 have he: (2:M)+t46 candidate 2=candidate := p860 2 candidate ((literalLe_order _ _).mpr hbound)
 apply ModelScheduler.uniform_candidate_covered (2:M) (t46 candidate 2) store
 intro s
 obtain ⟨hist,hr,hh⟩ := huniform (storeDecode s)
 refine ⟨candidate,s,hist,?_,?_,hh⟩
 · rw [he]
 · simpa only [candidateEntry,commandCfgCode,ModelScheduler.storeCode_decode] using hr
end ZF209.ModelCommands
end


