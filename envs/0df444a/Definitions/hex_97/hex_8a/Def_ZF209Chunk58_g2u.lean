-- Prove2me | Definitions.hex_97.hex_8a.Def_ZF209Chunk58_g2u
-- name    : ZF209Chunk58_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:04:39.779796+00:00
-- url     : https://prove2.me/theorems/978adb61-14a9-5486-a9a6-de6960eb83cd
-- title:
--   ZF209Chunk58_g2u
-- statement:
--   ZF209Chunk58_g2u is a chunk of the ZF209 development, importing the published server chain AesopInit and chunks 47r2, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57 in their g2u server modules plus Std. It carries the model residual iteration, program reversal, program append and rebase, list algebra and map accumulator units of the coded model. $$\\mathrm{residualIteration}(n)=\\mathrm{step}(n)$$ The residual iteration is the one-step residual construction of the coded model. Formalization Note: Definitions-chunk submission; envelope repoints to the published SERVER chain ending in Def_ZF209Chunk57_g2u (job 0a248233 PUBLISHED run445); body verbatim from canonical chunk 58 modulo envelope, no scrubs needed.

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
/-! unit: ModelResidualIteration (from ProofSources/ModelResidualIteration.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def residualIterationBlueprint : PR.Blueprint 1 where
 zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])
 succ := .mkSigma (residualTailGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))
noncomputable def residualIterationConstruction : PR.Construction M residualIterationBlueprint where
 zero := fun v => v 0
 succ := fun _ _ z => residualTail z
 zero_defined := .mk (by intro v; simp [residualIterationBlueprint])
 succ_defined := .mk (by intro v; simp [residualIterationBlueprint,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,residualTail_defined.iff])
noncomputable def residualIter (k n : M) : M := residualIterationConstruction.result ![n] k
def residualIterGraph : 𝚺ᴬ₁.Semisentence 3 := residualIterationBlueprint.resultDef
lemma residualIterGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (residualIter (M:=M)) residualIterGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact residualIterationConstruction.result_defined_iff _)
lemma residualIter_zero (n : M) : residualIter 0 n=n := residualIterationConstruction.result_zero ![n]
lemma residualIter_succ (k n : M) : residualIter (k+1) n=residualTail (residualIter k n) :=
 residualIterationConstruction.result_succ ![n] k
instance residualIter_definable : 𝚺ᴬ₁-Function₂ (residualIter (M:=M)) := residualIterGraph_defined.to_definable
lemma residualIter_at_zero (k : M) : residualIter k (0:M)=0 := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => exact residualIter_zero 0
 case succ k ih => rw [residualIter_succ,ih,residualTail_zero]
lemma residualIter_commute (k n : M) : residualIter k (residualTail n)=residualIter (k+1) n := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => rw [residualIter_zero,residualIter_succ,residualIter_zero]
 case succ k ih => rw [residualIter_succ,ih,residualIter_succ (k+1)]
lemma residualIter_stops (k n : M) (hn:n≤k) : residualIter k n=0 := by
 have hh : ∀k : M, ∀n≤k, residualIter k n=0 := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
   intro n hn
   have hz:n=0 := le_antisymm hn (by simp)
   rw [hz,residualIter_zero]
  case succ k ih =>
   intro n hn
   by_cases hz:n=0
   · rw [hz,residualIter_at_zero]
   · rw [←residualIter_commute]
     apply ih
     have hlt := residualTail_lt n (pos_iff_ne_zero.mpr hz)
     exact lt_succ_iff_le.mp (lt_of_lt_of_le hlt hn)
 exact hh k n hn
end ZF209.ModelCommands
end

section
/-! unit: ModelProgramReverse (from ProofSources/ModelProgramReverse.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def programReverseBlueprint : PR.Blueprint 2 where
 zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)])
 succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (residualIterGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (reverseCommandStepGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))))))
noncomputable def programReverseConstruction : PR.Construction M programReverseBlueprint where
 zero := fun v => v 1
 succ := fun v i z => reverseCommandStep (residualIter i (v 0)) z
 zero_defined := .mk (by intro v; simp [programReverseBlueprint])
 succ_defined := .mk (by
  intro v
  simp [programReverseBlueprint,Semiformula.eval_rew,Function.comp_def,
   Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,residualIterGraph_defined.iff,reverseCommandStep_defined.iff])
noncomputable def programReverseSteps (k n b:M) : M := programReverseConstruction.result ![n,b] k
def programReverseStepsGraph : 𝚺ᴬ₁.Semisentence 4 := programReverseBlueprint.resultDef
lemma programReverseSteps_defined : 𝚺ᴬ₁.DefinedFunction₃ (programReverseSteps (M:=M)) programReverseStepsGraph := .mk (by
 intro v
 have hv:v=![v 0,v 1,v 2,v 3] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]; exact programReverseConstruction.result_defined_iff _)
instance programReverseSteps_definable : 𝚺ᴬ₁-Function₃ (programReverseSteps (M:=M)) := programReverseSteps_defined.to_definable
lemma programReverseSteps_zero (n b:M) : programReverseSteps 0 n b=b := programReverseConstruction.result_zero ![n,b]
lemma programReverseSteps_succ (k n b:M) : programReverseSteps (k+1) n b=
 reverseCommandStep (residualIter k n) (programReverseSteps k n b) := programReverseConstruction.result_succ ![n,b] k
noncomputable def programReverseOnto (n b:M) : M := programReverseSteps n n b
lemma programReverseSteps_cons (k:M) (c:Command M) (n b:M) :
 programReverseSteps (k+1) (commandCode c n+1) b=programReverseSteps k n (commandCode c b+1) := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => simp only [programReverseSteps_succ,residualIter_zero,programReverseSteps_zero,reverseCommandStep_cons]
 case succ k ih =>
  rw [programReverseSteps_succ (k+1),←residualIter_commute,residualTail_code,ih,programReverseSteps_succ k]
lemma programReverseSteps_stable_add (n b j:M) : programReverseSteps (n+j) n b=programReverseSteps n n b := by
 induction j using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => simp
 case succ j ih =>
  rw [←add_assoc,programReverseSteps_succ,residualIter_stops _ n (by simp),reverseCommandStep_zero,ih]
lemma programReverseSteps_stable {k n:M} (b:M) (h:n≤k) : programReverseSteps k n b=programReverseSteps n n b := by
 obtain ⟨j,hj⟩ := exists_add_of_le h
 rw [hj,programReverseSteps_stable_add]
lemma programReverseOnto_zero (b:M) : programReverseOnto 0 b=b := programReverseSteps_zero 0 b
lemma programReverseOnto_cons (c:Command M) (n b:M) :
 programReverseOnto (commandCode c n+1) b=programReverseOnto n (commandCode c b+1) := by
 have hn:n≤commandCode c n := commandCode_tail_le c n
 change programReverseSteps (commandCode c n+1) (commandCode c n+1) b=programReverseSteps n n (commandCode c b+1)
 rw [programReverseSteps_cons,programReverseSteps_stable _ hn]
attribute [irreducible] programReverseStepsGraph
end ZF209.ModelCommands
end

section
/-! unit: ModelProgramAppend (from ProofSources/ModelProgramAppend.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
instance programReverseOnto_definable : 𝚺ᴬ₁-Function₂ (programReverseOnto (M:=M)) := by
 unfold programReverseOnto; aesop (config := { terminal := true }) (rule_sets := [Definability])
noncomputable def programAppend (n b:M) : M := programReverseOnto (programReverseOnto n 0) b
instance programAppend_definable : 𝚺ᴬ₁-Function₂ (programAppend (M:=M)) := by
 unfold programAppend; aesop (config := { terminal := true }) (rule_sets := [Definability])
lemma programAppend_zero (b:M) : programAppend 0 b=b := by simp only [programAppend,programReverseOnto_zero]
lemma residual_reconstruct (n:M) (hn:n≠0) :
 commandCode (parseCommand (modelPredecessor n)).1 (parseCommand (modelPredecessor n)).2+1=n := by
 rw [commandCode_parse,modelPredecessor_of_pos n (pos_iff_ne_zero.mpr hn)]
lemma programReverseOnto_reverseOnto (n:M) : ∀ b c:M,
 programReverseOnto (programReverseOnto n b) c=programReverseOnto b (programAppend n c) := by
 induction n using ISigma1.pi1_order_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case ind n ih =>
  by_cases hn:n=0
  · subst n; intro b c; simp only [programReverseOnto_zero,programAppend_zero]
  · have hrec:=residual_reconstruct n hn
    have hlt:(parseCommand (modelPredecessor n)).2<n := by
     simpa only [hrec] using command_residual_descends (parseCommand (modelPredecessor n)).1 (parseCommand (modelPredecessor n)).2
    have hh:=ih (parseCommand (modelPredecessor n)).2 hlt
    intro b c
    nth_rw 1 [←hrec]
    rw [programReverseOnto_cons,hh,programReverseOnto_cons]
    congr 1
    conv_rhs => rw [←hrec]
    simp only [programAppend,programReverseOnto_cons]
    conv_rhs => rw [hh,programReverseOnto_cons,programReverseOnto_zero]
    rfl
lemma programAppend_cons (c:Command M) (n b:M) :
 programAppend (commandCode c n+1) b=commandCode c (programAppend n b)+1 := by
 simp only [programAppend,programReverseOnto_cons]
 rw [programReverseOnto_reverseOnto,programReverseOnto_cons,programReverseOnto_zero]
 rfl
end ZF209.ModelCommands
end

section
/-! unit: ModelProgramAppendGraph (from ProofSources/ModelProgramAppendGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def programReverseOntoGraph : 𝚺ᴬ₁.Semisentence 3 :=
 programReverseStepsGraph.rew (Rew.bind (L:=ℒₒᵣ) ![#0,#1,#1,#2] Empty.elim)
lemma programReverseOnto_defined : 𝚺ᴬ₁.DefinedFunction₂ (programReverseOnto (M:=M)) programReverseOntoGraph := .mk (by
 intro v
 simp [programReverseOntoGraph,programReverseOnto,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,programReverseSteps_defined.iff])

def programAppendGraphOf (φ : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))))
def programAppendGraph : 𝚺ᴬ₁.Semisentence 3 := programAppendGraphOf programReverseOntoGraph
lemma programAppendGraphOf_eval (φ : 𝚺ᴬ₁.Semisentence 3) (f:M→M→M)
 (hf:𝚺ᴬ₁.DefinedFunction₂ f φ) (v:Fin 3→M) :
 (programAppendGraphOf φ).val.Evalb v ↔ v 0=f (f (v 1) 0) (v 2) := by
 simp [programAppendGraphOf,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,hf.iff]
lemma programAppend_defined : 𝚺ᴬ₁.DefinedFunction₂ (programAppend (M:=M)) programAppendGraph := .mk (by
 intro v
 exact programAppendGraphOf_eval _ _ programReverseOnto_defined v)
end ZF209.ModelCommands
end

section
/-! unit: ModelProgramRebase (from ProofSources/ModelProgramRebase.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Splice a continuation into the residual program pointer; preserve packed store literally. -/
noncomputable def rebaseCfg (code tail:M) : M :=
 modelCantor (programAppend (modelUnpairLeft code) tail) (modelUnpairRight code)
lemma rebaseCfg_cfg (pointer:M) (s:Store M) (tail:M) :
 rebaseCfg (commandCfgCode pointer s) tail=commandCfgCode (programAppend pointer tail) s := by
 simp only [rebaseCfg,commandCfgCode,modelUnpairLeft_pair,modelUnpairRight_pair]
lemma rebaseCfg_exhausted (s:Store M) (tail:M) : rebaseCfg (commandCfgCode 0 s) tail=commandCfgCode tail s := by
 rw [rebaseCfg_cfg,programAppend_zero]
lemma rebaseCfg_step (tail:M) {before after:M} (h:codedCommandStep before after) :
 codedCommandStep (rebaseCfg before tail) (rebaseCfg after tail) := by
 rcases h with ⟨c,next,s,s',rfl,rfl,he⟩
 rw [rebaseCfg_cfg,rebaseCfg_cfg,programAppend_cons]
 exact codedCommandStep_of_eval c (programAppend next tail) s s' he
lemma rebaseCfg_halt (tail:M) {code:M} (h:haltAt code) : haltAt (rebaseCfg code tail) := by
 rcases h with ⟨next,s,rfl,hh⟩
 rw [rebaseCfg_cfg,programAppend_cons]
 exact ⟨programAppend next tail,s,rfl,hh⟩
def rebaseCfgGraphOf (app : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (app ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))))))))
def rebaseCfgGraph : 𝚺ᴬ₁.Semisentence 3 := rebaseCfgGraphOf programAppendGraph
lemma rebaseCfgGraphOf_eval (app : 𝚺ᴬ₁.Semisentence 3) (f:M→M→M)
 (hf:𝚺ᴬ₁.DefinedFunction₂ f app) (v:Fin 3→M) :
 (rebaseCfgGraphOf app).val.Evalb v ↔
 v 0=modelCantor (f (modelUnpairLeft (v 1)) (v 2)) (modelUnpairRight (v 1)) := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hl (z n:M) : unpairLeftGraph.val.Evalb ![z,n] ↔ z=modelUnpairLeft n :=
  graphValue_spec unpairLeftGraph unpairLeftGraph_total z ![n]
 have hr (z n:M) : unpairRightGraph.val.Evalb ![z,n] ↔ z=modelUnpairRight n :=
  graphValue_spec unpairRightGraph unpairRightGraph_total z ![n]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [rebaseCfgGraphOf,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,
 Empty.eq_elim,hv,hc,hl,hr,hf.iff]
lemma rebaseCfg_defined : 𝚺ᴬ₁.DefinedFunction₂ (rebaseCfg (M:=M)) rebaseCfgGraph := .mk (by
 intro v; exact rebaseCfgGraphOf_eval _ _ programAppend_defined v)
instance rebaseCfg_definable : 𝚺ᴬ₁-Function₂ (rebaseCfg (M:=M)) := rebaseCfg_defined.to_definable
end ZF209.ModelCommands
end

section
/-! unit: ModelListAlgebra (from ProofSources/ModelListAlgebra.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma append_nil (n:M) : append n 0=n := by
 induction n using ISigma1.sigma1_order_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case ind n ih =>
  by_cases hn:n=0
  · subst n; exact append_zero 0
  · have hp:=pos_iff_ne_zero.mpr hn
    have hh:=ih _ (modelListTail_lt n hp)
    nth_rw 1 [←modelList_reconstruct n hp]
    rw [append_cons,hh,modelList_reconstruct n hp]
lemma append_assoc (n:M) : ∀b c:M,append (append n b) c=append n (append b c) := by
 induction n using ISigma1.pi1_order_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case ind n ih =>
  by_cases hn:n=0
  · subst n; intro b c; simp only [append_zero]
  · have hp:=pos_iff_ne_zero.mpr hn
    have hh:=ih _ (modelListTail_lt n hp)
    intro b c
    rw [←modelList_reconstruct n hp]
    simp only [append_cons,hh]
lemma reverseOnto_append (n:M) : ∀b c:M,
 reverseOnto (append n b) c=reverseOnto b (reverseOnto n c) := by
 induction n using ISigma1.pi1_order_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case ind n ih =>
  by_cases hn:n=0
  · subst n; intro b c; simp only [append_zero,reverseOnto_zero]
  · have hp:=pos_iff_ne_zero.mpr hn
    have hh:=ih _ (modelListTail_lt n hp)
    intro b c
    rw [←modelList_reconstruct n hp]
    simp only [append_cons,reverseOnto_cons,hh]
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelMapAccumulator (from ProofSources/ModelMapAccumulator.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def mapBlueprint (φ:𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 3 where
 zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)])
 succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![]))))) (listConsGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))))))))))
noncomputable def mapConstruction (φ:𝚺ᴬ₁.Semisentence 3) (f:M→M→M)
 (hf:𝚺ᴬ₁.DefinedFunction₂ f φ) : PR.Construction M (mapBlueprint φ) where
 zero := fun v=>v 1
 succ := fun v i z=>if modelTailIter i (v 0)=0 then z else
  modelListCons (f (modelListHead (modelTailIter i (v 0))) (v 2)) z
 zero_defined := .mk (by intro v; simp [mapBlueprint])
 succ_defined := .mk (by
  intro v
  by_cases h:modelTailIter (v 2) (v 3)=0
  all_goals simp [mapBlueprint,Semiformula.eval_rew,Function.comp_def,
   Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,
   tailIterationGraph_defined.iff,ruleHead_defined.iff,ruleCons_defined.iff,hf.iff,h])
noncomputable def mapSteps (φ:𝚺ᴬ₁.Semisentence 3) (f:M→M→M)
 (hf:𝚺ᴬ₁.DefinedFunction₂ f φ) (k n b t:M) : M :=
 (mapConstruction φ f hf).result ![n,b,t] k
def mapStepsGraph (φ:𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 5 := (mapBlueprint φ).resultDef
variable (φ:𝚺ᴬ₁.Semisentence 3) (f:M→M→M) (hf:𝚺ᴬ₁.DefinedFunction₂ f φ)
lemma mapSteps_defined : 𝚺ᴬ₁.DefinedFunction₄ (mapSteps φ f hf) (mapStepsGraph φ) := .mk (by
 intro v
 have hv:v=![v 0,v 1,v 2,v 3,v 4] := by
  funext i
  refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  refine Fin.cases rfl (fun j=>?_) j
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact (mapConstruction φ f hf).result_defined_iff _)
instance mapSteps_definable : 𝚺ᴬ₁-Function₄ (mapSteps φ f hf) := (mapSteps_defined φ f hf).to_definable
lemma mapSteps_zero (n b t:M) : mapSteps φ f hf 0 n b t=b := (mapConstruction φ f hf).result_zero _
lemma mapSteps_succ (k n b t:M) : mapSteps φ f hf (k+1) n b t=
 if modelTailIter k n=0 then mapSteps φ f hf k n b t else
 modelListCons (f (modelListHead (modelTailIter k n)) t) (mapSteps φ f hf k n b t) :=
 (mapConstruction φ f hf).result_succ _ k
lemma mapSteps_cons (k a n b t:M) :
 mapSteps φ f hf (k+1) (modelListCons a n) b t=mapSteps φ f hf k n (modelListCons (f a t) b) t := by
 haveI : 𝚺ᴬ₁-Function₂ f := hf.to_definable
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => simp only [mapSteps_succ,modelTailIter_zero,
   if_neg (cons_ne_zero a n),modelListHead_cons,mapSteps_zero]
 case succ k ih =>
  rw [mapSteps_succ φ f hf (k+1),←modelTailIter_commute,modelListTail_cons,ih,mapSteps_succ]
lemma mapSteps_stable_add (n b t j:M) : mapSteps φ f hf (n+j) n b t=mapSteps φ f hf n n b t := by
 induction j using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => simp
 case succ j ih =>
  rw [←add_assoc,mapSteps_succ,if_pos (modelTailIter_stops _ n (by simp)),ih]
lemma mapSteps_stable {k n:M} (b t:M) (h:n≤k) : mapSteps φ f hf k n b t=mapSteps φ f hf n n b t := by
 obtain ⟨j,hj⟩ := exists_add_of_le h
 rw [hj,mapSteps_stable_add]
noncomputable def mapReverse (n b t:M) : M := mapSteps φ f hf n n b t
instance mapReverse_definable : 𝚺ᴬ₁-Function₃ (mapReverse φ f hf) := by
 unfold mapReverse
 aesop (config := { terminal := true }) (rule_sets := [Definability])
lemma mapReverse_zero (b t:M) : mapReverse φ f hf 0 b t=b := mapSteps_zero φ f hf 0 b t
lemma mapReverse_cons (a n b t:M) :
 mapReverse φ f hf (modelListCons a n) b t=mapReverse φ f hf n (modelListCons (f a t) b) t := by
 have hp:0<modelListCons a n := pos_iff_ne_zero.mpr (cons_ne_zero a n)
 obtain ⟨k,hk⟩ := eq_succ_of_pos hp
 have hn:n<modelListCons a n := by
  simpa only [modelListTail_cons] using modelListTail_lt (modelListCons a n) hp
 have hnk:n≤k := lt_succ_iff_le.mp (hk ▸ hn)
 change mapSteps φ f hf (modelListCons a n) (modelListCons a n) b t=mapSteps φ f hf n n (modelListCons (f a t) b) t
 nth_rw 1 [hk]
 rw [mapSteps_cons,mapSteps_stable φ f hf _ _ hnk]
attribute [irreducible] mapStepsGraph
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelListMap (from ProofSources/ModelListMap.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (φ:𝚺ᴬ₁.Semisentence 3) (f:M→M→M) (hf:𝚺ᴬ₁.DefinedFunction₂ f φ)
lemma mapReverse_acc (n:M) : ∀b t:M,
 mapReverse φ f hf n b t=append (mapReverse φ f hf n 0 t) b := by
 haveI : 𝚺ᴬ₁-Function₂ f := hf.to_definable
 induction n using ISigma1.pi1_order_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case ind n ih =>
  by_cases hn:n=0
  · subst n; intro b t; simp only [mapReverse_zero,append_zero]
  · have hp:=pos_iff_ne_zero.mpr hn
    have hh:=ih _ (modelListTail_lt n hp)
    intro b t
    rw [←modelList_reconstruct n hp]
    simp only [mapReverse_cons]
    rw [hh (modelListCons (f (modelListHead n) t) b) t,
      hh (modelListCons (f (modelListHead n) t) 0) t,append_assoc,append_cons,append_zero]
noncomputable def map (n t:M) : M := reverseOnto (mapReverse φ f hf n 0 t) 0
instance map_definable : 𝚺ᴬ₁-Function₂ (map φ f hf) := by
 unfold map
 aesop (config := { terminal := true }) (rule_sets := [Definability])
lemma map_zero (t:M) : map φ f hf 0 t=0 := by simp only [map,mapReverse_zero,reverseOnto_zero]
lemma map_cons (a n t:M) : map φ f hf (modelListCons a n) t=modelListCons (f a t) (map φ f hf n t) := by
 change reverseOnto (mapReverse φ f hf (modelListCons a n) 0 t) 0=
  modelListCons (f a t) (reverseOnto (mapReverse φ f hf n 0 t) 0)
 rw [mapReverse_cons,mapReverse_acc,reverseOnto_append,reverseOnto_cons,reverseOnto_zero]
lemma map_ne_zero {n:M} (t:M) (hn:n≠0) : map φ f hf n t≠0 := by
 rw [←modelList_reconstruct n (pos_iff_ne_zero.mpr hn),map_cons]
 exact cons_ne_zero _ _
lemma map_head {n:M} (t:M) (hn:n≠0) :
 modelListHead (map φ f hf n t)=f (modelListHead n) t := by
 rw [←modelList_reconstruct n (pos_iff_ne_zero.mpr hn)]
 simp only [map_cons,modelListHead_cons]
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelMapGraph (from ProofSources/ModelMapGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def mapReverseGraph (φ:𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 :=
 (mapStepsGraph φ).rew (Rew.bind (L:=ℒₒᵣ) ![#0,#1,#1,#2,#3] Empty.elim)
lemma mapReverse_defined (φ:𝚺ᴬ₁.Semisentence 3) (f:M→M→M)
 (hf:𝚺ᴬ₁.DefinedFunction₂ f φ) : 𝚺ᴬ₁.DefinedFunction₃ (mapReverse φ f hf) (mapReverseGraph φ) := .mk (by
 intro v
 simp [mapReverseGraph,mapReverse,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,(mapSteps_defined φ f hf).iff])
def mapGraphOf (mr:𝚺ᴬ₁.Semisentence 4) (rev:𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mr ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (rev ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))))))
def mapGraph (φ:𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 :=
 mapGraphOf (mapReverseGraph φ) reverseOntoGraph
lemma mapGraphOf_eval (mr:𝚺ᴬ₁.Semisentence 4) (rev:𝚺ᴬ₁.Semisentence 3)
 (r:M→M→M→M) (v:M→M→M) (hr:𝚺ᴬ₁.DefinedFunction₃ r mr)
 (hv:𝚺ᴬ₁.DefinedFunction₂ v rev) (xs:Fin 3→M) :
 (mapGraphOf mr rev).val.Evalb xs ↔ xs 0=v (r (xs 1) 0 (xs 2)) 0 := by
 simp [mapGraphOf,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,hr.iff,hv.iff]
lemma map_defined (φ:𝚺ᴬ₁.Semisentence 3) (f:M→M→M)
 (hf:𝚺ᴬ₁.DefinedFunction₂ f φ) : 𝚺ᴬ₁.DefinedFunction₂ (map φ f hf) (mapGraph φ) := .mk (by
 intro v
 exact mapGraphOf_eval _ _ _ _ (mapReverse_defined φ f hf) reverseOnto_defined v)
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelProgramRebaseHistory (from ProofSources/ModelProgramRebaseHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def rebaseHistory (code tail:M) : M :=
 ModelOperationalConcat.map rebaseCfgGraph rebaseCfg rebaseCfg_defined code tail
lemma rebaseHistory_head {code:M} (tail:M) (h:code≠0) :
 modelListHead (rebaseHistory code tail)=rebaseCfg (modelListHead code) tail :=
 ModelOperationalConcat.map_head _ _ _ tail h
lemma rebaseHistory_halt {code:M} (tail:M) (hn:code≠0) (h:haltAt (modelListHead code)) :
 haltAt (modelListHead (rebaseHistory code tail)) := by
 rw [rebaseHistory_head tail hn]
 exact rebaseCfg_halt tail h
lemma rebaseHistory_exhausted {code:M} (tail:M) (s:Store M) (hn:code≠0)
 (h:modelListHead code=commandCfgCode 0 s) :
 modelListHead (rebaseHistory code tail)=commandCfgCode tail s := by
 rw [rebaseHistory_head tail hn,h,rebaseCfg_exhausted]
end ZF209.ModelCommands
end


