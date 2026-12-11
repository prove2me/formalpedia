-- Prove2me | Definitions.hex_bb.hex_de.Def_ZF209Chunk59ma_g2u
-- name    : ZF209Chunk59ma_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:19:01.67048+00:00
-- url     : https://prove2.me/theorems/bbde6c1e-aca6-5e6e-aca3-57ac08901141
-- title:
--   ZF209Chunk59ma_g2u
-- statement:
--   ZF209Chunk59ma_g2u is a chunk of the ZF209 development, importing the published chain through Def_ZF209Chunk58_g2u plus Std. It is the first finer recut piece (ModelHistoryMap, ModelProgramRebaseRun, ModelCGenCompilation) of the burned ZF209Chunk59_g2u body, byte-verbatim unit-boundary slice of that body with the published 57/58 full-chain envelope. $$\mathrm{module}$$ Formalization Note: Definitions-chunk submission; finer recut per wave6/zf209/report-zf59recut.md (concat of ma+mb+mc bodies byte-exact == burned body ba1c19c0 17814B; no single hog, hottest 999ms, timeout attributed to server env-load floor — env-floor risk retained); predecessor in envelope is published Def_ZF209Chunk58_g2u (9879bb84); maxHeartbeats absent; NEVER repost burned 59_g2u c7cb6add.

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
/-! unit: ModelHistoryMap (from ProofSources/ModelHistoryMap.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def mapPreservesFormula (φ ψ:ArithmeticSemiformula Nat 1) (mg:𝚺ᴬ₁.Semisentence 3) :
 ArithmeticSemiformula Nat 1 := (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (mg ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((Semiterm.fvar 2) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (ψ ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
lemma mapPreservesFormula_eval (φ ψ:ArithmeticSemiformula Nat 1) (γ:𝚺ᴬ₁.Semisentence 3)
 (f:M→M→M) (hf:𝚺ᴬ₁.DefinedFunction₂ f γ) (ρ:Nat→M) (F G:M→Prop)
 (hF:∀n,φ.Eval ![n] ρ ↔ F n) (hG:∀n,ψ.Eval ![n] ρ ↔ G n) (n:M) :
 (mapPreservesFormula φ ψ (mapGraph γ)).Eval ![n] ρ ↔ (F n→G (map γ f hf n (ρ 2))) := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [mapPreservesFormula,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,hv,hF,hG,(map_defined γ f hf).iff]
/-- Transport every internally coded rooted history through an actual Sigma1-coded
map. Both history predicates have explicit first-order definitions; no bound on
history length is assumed. The map retains a model-valued parameter. -/
lemma history_map (φ ψ:ArithmeticSemiformula Nat 1) (γ:𝚺ᴬ₁.Semisentence 3)
 (f:M→M→M) (hf:𝚺ᴬ₁.DefinedFunction₂ f γ) (ρ:Nat→M) (F G:M→Prop)
 (hF:∀n,φ.Eval ![n] ρ ↔ F n) (hG:∀n,ψ.Eval ![n] ρ ↔ G n)
 (R S:M→M→Prop) (t:M) (ht:ρ 2=t) (zero:¬F 0)
 (single:∀a,F (modelListCons a 0)→G (modelListCons (f a t) 0))
 (fcons:∀a b,b≠0→(F (modelListCons a b) ↔ F b ∧ R (modelListHead b) a))
 (gcons:∀a b,b≠0→(G (modelListCons a b) ↔ G b ∧ S (modelListHead b) a))
 (step:∀a b,R a b→S (f a t) (f b t)) :
 ∀n,F n→G (map γ f hf n t) := by
 apply model_list_induction (mapPreservesFormula φ ψ (mapGraph γ)) ρ
  (fun n=>F n→G (map γ f hf n t))
  (by intro n; simpa only [ht] using mapPreservesFormula_eval φ ψ γ f hf ρ F G hF hG n)
 · intro h; exact False.elim (zero h)
 · intro a b ih hab
   rw [map_cons]
   by_cases hb:b=0
   · subst b; rw [map_zero]; exact single a hab
   · have parts: F b ∧ R (modelListHead b) a := (fcons a b hb).mp hab
     apply (gcons _ _ (map_ne_zero γ f hf t hb)).mpr
     refine ⟨ih parts.1,?_⟩
     rw [map_head γ f hf t hb]
     exact step _ _ parts.2
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelProgramRebaseRun (from ProofSources/ModelProgramRebaseRun.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation ModelOperationalConcat
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Rebase an actual arbitrary model-sized rooted command run, preserving every store
and transition. No external List map substitutes for the internal code construction. -/
lemma rebase_run (initial code tail:M) (h:runHistory initial code) :
 runHistory (rebaseCfg initial tail) (rebaseHistory code tail) := by
 let ρ:Nat→M := fun i=>if i=0 then initial else if i=1 then rebaseCfg initial tail else tail
 have hF:∀z,(rootedRunFormula 0).Eval ![z] ρ ↔ runHistory initial z := by
  intro z; simpa [ρ] using rootedRunFormula_eval 0 ρ z
 have hG:∀z,(rootedRunFormula 1).Eval ![z] ρ ↔ runHistory (rebaseCfg initial tail) z := by
  intro z; simpa [ρ] using rootedRunFormula_eval 1 ρ z
 apply history_map (rootedRunFormula 0) (rootedRunFormula 1) rebaseCfgGraph
  rebaseCfg rebaseCfg_defined ρ (runHistory initial) (runHistory (rebaseCfg initial tail))
  hF hG codedCommandStep codedCommandStep tail (by simp [ρ])
  (by intro hz; exact hz.1 rfl) ?_ (runHistory_cons_nonempty initial)
  (runHistory_cons_nonempty (rebaseCfg initial tail)) (fun a b hs=>rebaseCfg_step tail hs) code h
 intro a ha
 have he:a=initial := by
  have hr:=(modelTrace_cons (runEdge initial) a 0).mp ha.2
  simpa [runEdge] using hr.2
 subst a
 exact runHistory_singleton _
lemma rebase_run_cfg (pc tail:M) (s:Store M) (code:M)
 (h:runHistory (commandCfgCode pc s) code) :
 runHistory (commandCfgCode (programAppend pc tail) s) (rebaseHistory code tail) := by
 simpa only [rebaseCfg_cfg] using rebase_run (commandCfgCode pc s) code tail h
/-- The exact splice contract needed by compiler composition, including early halt. -/
lemma rebase_run_result (pc tail:M) (s result:Store M) (code:M)
 (h:runHistory (commandCfgCode pc s) code)
 (ho:haltAt (modelListHead code) ∨ modelListHead code=commandCfgCode 0 result) :
 runHistory (commandCfgCode (programAppend pc tail) s) (rebaseHistory code tail) ∧
 (haltAt (modelListHead (rebaseHistory code tail)) ∨
 modelListHead (rebaseHistory code tail)=commandCfgCode tail result) := by
 refine ⟨rebase_run_cfg pc tail s code h,?_⟩
 rcases ho with hh|he
 · exact Or.inl (rebaseHistory_halt tail h.1 hh)
 · exact Or.inr (rebaseHistory_exhausted tail result h.1 he)
end ZF209.ModelCommands
end

section
/-! unit: ModelCGenCompilation (from ProofSources/ModelCGenCompilation.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem modelGen_compilable (i a:M) (h:compilable a) : compilable (t322 i a) := by
 obtain ⟨word,hw⟩ := h
 let tail:=macroPointer (modelGEN i) (0:M)
 refine ⟨programAppend word tail,?_⟩
 intro t w
 obtain ⟨hist,hr,ho⟩ := hw t w
 obtain ⟨hb,hend⟩ := rebase_run_result word tail ⟨t,w,0,0⟩ ⟨a,w,0,0⟩ hist hr ho
 rcases hend with hh|he
 · exact ⟨_,hb,Or.inl hh⟩
 · obtain ⟨out,hrun,hout⟩ := macro_history (modelGEN i) 0 ⟨a,w,0,0⟩ _ _ hb he
   exact ⟨out,hrun,Or.inr (by simpa only [modelGEN_total,cleanCfg] using hout)⟩
end ZF209.ModelCommands
end


