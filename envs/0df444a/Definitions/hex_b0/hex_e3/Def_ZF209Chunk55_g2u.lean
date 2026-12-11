-- Prove2me | Definitions.hex_b0.hex_e3.Def_ZF209Chunk55_g2u
-- name    : ZF209Chunk55_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:55:43.494823+00:00
-- url     : https://prove2.me/theorems/b0e3cdf8-fad9-50e3-be32-c9ea2aa933fc
-- title:
--   ZF209Chunk55_g2u
-- statement:
--   ZF209Chunk55_g2u is the next chunk of the ZF209 development, importing only the published server chain AesopInit+47r2_g2u+48_g2u+49_g2u+50_g2u+51_g2u+52_g2u+53_g2u+54_g2u+Std. It continues the canonical 55 body with the envelope repointed to the published server modules.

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
/-! unit: ModelCommandTotality (from ProofSources/ModelCommandTotality.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def exhausted (code:M) : Prop := ∃s:Store M,code=commandCfgCode 0 s
noncomputable def cfgFormula : ArithmeticSemiformula Nat 6 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (storeGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))))) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))
lemma cfgFormula_eval (ρ:Nat→M) (z pc t w d h:M) :
 cfgFormula.Eval ![z,pc,t,w,d,h] ρ ↔ z=commandCfgCode pc ⟨t,w,d,h⟩ := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [cfgFormula,commandCfgCode,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,hc,storeGraph_eval]
noncomputable def exhaustedFormula : ArithmeticSemiformula Nat 1 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (cfgFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))
lemma exhaustedFormula_eval (ρ:Nat→M) (z:M) : exhaustedFormula.Eval ![z] ρ ↔ exhausted z := by
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [exhaustedFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,cfgFormula_eval]
 constructor
 · rintro ⟨t,w,d,h,he⟩; exact ⟨⟨t,w,d,h⟩,he⟩
 · rintro ⟨⟨t,w,d,h⟩,he⟩; exact ⟨t,w,d,h,he⟩
def terminalFrom (pc:M) : Prop := ∀(s:Store M) (initial hist:M),
 runHistory initial hist → modelListHead hist=commandCfgCode pc s →
 ∃out:M,runHistory initial out ∧ (haltAt (modelListHead out) ∨ exhausted (modelListHead out))
noncomputable def terminalFromFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (runFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (cfgFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (runFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (haltFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (exhaustedFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))
lemma terminalFromFormula_eval (ρ:Nat→M) (pc:M) :
 terminalFromFormula.Eval ![pc] ρ ↔ terminalFrom pc := by
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [terminalFromFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,
 runFormula_eval,ruleHead_defined.iff,cfgFormula_eval,haltFormula_eval,exhaustedFormula_eval]
 constructor
 · intro h s initial hist hr hh
   exact h s.t s.w s.d s.h initial hist hr (by cases s; exact hh)
 · intro h t w d hh initial hist hr he
   exact h ⟨t,w,d,hh⟩ initial hist hr he
noncomputable def terminalFrom_certificate (ρ:Nat→M) :
 FormulaCertificate ρ 1 (fun v=>terminalFrom (v 0)) := by
 refine ⟨terminalFromFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (terminalFromFormula_eval ρ (v 0)).symm
/-- Every internally coded residual command word finishes or reaches an actual
failed SHIFT, from any given rooted prefix. Genuine first-order PA induction. -/
theorem command_totality : ∀pc:M,terminalFrom pc := by
 apply (terminalFrom_certificate (fun _=>0)).orderInduction
 intro pc ih
 change terminalFrom pc
 intro s initial hist hr hh
 by_cases hz:pc=0
 · exact ⟨hist,hr,Or.inr ⟨s,by simpa [hz] using hh⟩⟩
 · have hp:0<pc := pos_iff_ne_zero.mpr hz
   let parsed:=parseCommand (modelPredecessor pc)
   have he:commandCode parsed.1 parsed.2+1=pc := by
    rw [show commandCode parsed.1 parsed.2=modelPredecessor pc from commandCode_parse _]
    exact modelPredecessor_of_pos pc hp
   have ht:parsed.2<pc := by rw [←he]; exact command_residual_descends _ _
   cases hc:modelCommandEval parsed.1 s with
   | none =>
     refine ⟨hist,hr,Or.inl ?_⟩
     rw [hh,←he]
     exact command_failure_halt _ _ _ hc
   | some out =>
     have hs:codedCommandStep (modelListHead hist) (commandCfgCode parsed.2 out) := by
      rw [hh,←he]; exact codedCommandStep_of_eval _ _ _ _ hc
     exact ih parsed.2 ht out initial _ (runHistory_extend hr hs) (modelListHead_cons _ _)
end ZF209.ModelCommands
end

section
/-! unit: ModelReverseAccumulator (from ProofSources/ModelReverseAccumulator.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def reverseBlueprint : PR.Blueprint 2 where
 zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)])
 succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (listConsGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))))))))

noncomputable def reverseConstruction : PR.Construction M reverseBlueprint where
 zero := fun v => v 1
 succ := fun v i z => if modelTailIter i (v 0)=0 then z
   else modelListCons (modelListHead (modelTailIter i (v 0))) z
 zero_defined := .mk (by intro v; simp [reverseBlueprint])
 succ_defined := .mk (by
  intro v
  by_cases h:modelTailIter (v 2) (v 3)=0
  all_goals simp [reverseBlueprint,Semiformula.eval_rew,Function.comp_def,
   Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,
   tailIterationGraph_defined.iff,ruleHead_defined.iff,ruleCons_defined.iff,h])

noncomputable def reverseSteps (k n b:M) : M := reverseConstruction.result ![n,b] k

def reverseStepsGraph : 𝚺ᴬ₁.Semisentence 4 := reverseBlueprint.resultDef
lemma reverseSteps_defined : 𝚺ᴬ₁.DefinedFunction₃ (reverseSteps (M:=M)) reverseStepsGraph := .mk (by
 intro v
 have hv:v=![v 0,v 1,v 2,v 3] := by
  funext i
  refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact reverseConstruction.result_defined_iff _)
instance reverseSteps_definable : 𝚺ᴬ₁-Function₃ (reverseSteps (M:=M)) := reverseSteps_defined.to_definable
lemma reverseSteps_zero (n b:M) : reverseSteps 0 n b=b := reverseConstruction.result_zero ![n,b]
lemma reverseSteps_succ (k n b:M) : reverseSteps (k+1) n b=
 if modelTailIter k n=0 then reverseSteps k n b
 else modelListCons (modelListHead (modelTailIter k n)) (reverseSteps k n b) :=
 reverseConstruction.result_succ ![n,b] k

noncomputable def reverseOnto (n b:M) : M := reverseSteps n n b
instance cons_definable : 𝚺ᴬ₁-Function₂ (modelListCons (M:=M)) := ruleCons_defined.to_definable
instance head_definable : 𝚺ᴬ₁-Function₁ (modelListHead (M:=M)) := ruleHead_defined.to_definable
lemma cons_ne_zero (a b:M) : modelListCons a b≠0 := by
 exact ne_of_gt (by dsimp [modelListCons]; simp)
lemma reverseSteps_cons (k a n b:M) :
 reverseSteps (k+1) (modelListCons a n) b=reverseSteps k n (modelListCons a b) := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => simp only [reverseSteps_succ,modelTailIter_zero,
   if_neg (cons_ne_zero a n),modelListHead_cons,reverseSteps_zero]
 case succ k ih =>
  rw [reverseSteps_succ (k+1),←modelTailIter_commute,modelListTail_cons,ih,
    reverseSteps_succ k]
lemma reverseSteps_stable_add (n b j:M) : reverseSteps (n+j) n b=reverseSteps n n b := by
 induction j using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => simp
 case succ j ih =>
  rw [←add_assoc,reverseSteps_succ,if_pos (modelTailIter_stops _ n (by simp)),ih]
lemma reverseSteps_stable {k n:M} (b:M) (h:n≤k) : reverseSteps k n b=reverseSteps n n b := by
 obtain ⟨j,hj⟩ := exists_add_of_le h
 rw [hj,reverseSteps_stable_add]
lemma reverseOnto_zero (b:M) : reverseOnto 0 b=b := reverseSteps_zero 0 b
lemma reverseOnto_cons (a n b:M) :
 reverseOnto (modelListCons a n) b=reverseOnto n (modelListCons a b) := by
 have hp:0<modelListCons a n := pos_iff_ne_zero.mpr (cons_ne_zero a n)
 obtain ⟨k,hk⟩ := eq_succ_of_pos hp
 have hn:n<modelListCons a n := by
  simpa only [modelListTail_cons] using modelListTail_lt (modelListCons a n) hp
 have hnk:n≤k := lt_succ_iff_le.mp (hk ▸ hn)
 change reverseSteps (modelListCons a n) (modelListCons a n) b=reverseSteps n n (modelListCons a b)
 nth_rw 1 [hk]
 rw [reverseSteps_cons,reverseSteps_stable _ hnk]
attribute [irreducible] reverseStepsGraph
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelListAppend (from ProofSources/ModelListAppend.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
instance reverseOnto_definable : 𝚺ᴬ₁-Function₂ (reverseOnto (M:=M)) := by
 unfold reverseOnto
 aesop (config := { terminal := true }) (rule_sets := [Definability])
noncomputable def append (n b:M) : M := reverseOnto (reverseOnto n 0) b
instance append_definable : 𝚺ᴬ₁-Function₂ (append (M:=M)) := by
 unfold append
 aesop (config := { terminal := true }) (rule_sets := [Definability])
lemma append_zero (b:M) : append 0 b=b := by simp only [append,reverseOnto_zero]
lemma reverseOnto_reverseOnto (n:M) : ∀ b c:M,
 reverseOnto (reverseOnto n b) c=reverseOnto b (append n c) := by
 induction n using ISigma1.pi1_order_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case ind n ih =>
  by_cases hn:n=0
  · subst n; intro b c; simp only [reverseOnto_zero,append_zero]
  · have hp:=pos_iff_ne_zero.mpr hn
    have hrec:=modelList_reconstruct n hp
    have hlt:=modelListTail_lt n hp
    have hh:=ih (modelListTail n) hlt
    intro b c
    nth_rw 1 [←hrec]
    rw [reverseOnto_cons,hh,reverseOnto_cons]
    congr 1
    conv_rhs => rw [←hrec]
    simp only [append,reverseOnto_cons]
    conv_rhs => rw [hh,reverseOnto_cons,reverseOnto_zero]
    rfl
lemma append_cons (a n b:M) : append (modelListCons a n) b=modelListCons a (append n b) := by
 simp only [append,reverseOnto_cons]
 rw [reverseOnto_reverseOnto,reverseOnto_cons,reverseOnto_zero]
 rfl
lemma append_ne_zero_right (n:M) {b:M} (hb:b≠0) : append n b≠0 := by
 by_cases hn:n=0
 · subst n; simpa only [append_zero] using hb
 · rw [←modelList_reconstruct n (pos_iff_ne_zero.mpr hn),append_cons]
   exact cons_ne_zero _ _
lemma append_head_eq (n b c:M) (h:modelListHead b=modelListHead c) :
 modelListHead (append n b)=modelListHead (append n c) := by
 by_cases hn:n=0
 · subst n; simpa only [append_zero] using h
 · rw [←modelList_reconstruct n (pos_iff_ne_zero.mpr hn)]
   simp only [append_cons,modelListHead_cons]

end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelAppendGraph (from ProofSources/ModelAppendGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def reverseOntoGraph : 𝚺ᴬ₁.Semisentence 3 :=
 reverseStepsGraph.rew (Rew.bind (L:=ℒₒᵣ) ![#0,#1,#1,#2] Empty.elim)
lemma reverseOnto_defined : 𝚺ᴬ₁.DefinedFunction₂ (reverseOnto (M:=M)) reverseOntoGraph := .mk (by
 intro v
 simp [reverseOntoGraph,reverseOnto,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,reverseSteps_defined.iff])

def appendGraphOf (φ : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))))
def appendGraph : 𝚺ᴬ₁.Semisentence 3 := appendGraphOf reverseOntoGraph
lemma appendGraphOf_eval (φ : 𝚺ᴬ₁.Semisentence 3) (f:M→M→M)
 (hf:𝚺ᴬ₁.DefinedFunction₂ f φ) (v:Fin 3→M) :
 (appendGraphOf φ).val.Evalb v ↔ v 0=f (f (v 1) 0) (v 2) := by
 simp [appendGraphOf,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,hf.iff]
lemma append_defined : 𝚺ᴬ₁.DefinedFunction₂ (append (M:=M)) appendGraph := .mk (by
 intro v
 exact appendGraphOf_eval _ _ reverseOnto_defined v)
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelListInduction (from ProofSources/ModelListInduction.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def boundedFormula (φ:ArithmeticSemiformula Nat 1) : ArithmeticSemiformula Nat 1 :=
 (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 0) (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))
lemma boundedFormula_eval (φ:ArithmeticSemiformula Nat 1) (ρ:Nat→M) (P:M→Prop)
 (hP:∀n,φ.Eval ![n] ρ ↔ P n) (n:M) :
 (boundedFormula φ).Eval ![n] ρ ↔ ∀y<n,P y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [boundedFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,hP]
lemma pa_order_induction (φ:ArithmeticSemiformula Nat 1) (ρ:Nat→M) (P:M→Prop)
 (hP:∀n,φ.Eval ![n] ρ ↔ P n)
 (step:∀n,(∀m<n,P m)→P n) : ∀n,P n := by
 haveI : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
  models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
 have allBounded : ∀n:M,∀m<n,P m := by
  refine InductionScheme.succ_induction (C:=Set.univ) (P:=fun n:M=>∀m<n,P m) ?_ ?_ ?_
  · exact ⟨ρ,boundedFormula φ,by trivial,fun n=>(boundedFormula_eval φ ρ P hP n).symm⟩
  · intro m hm; exact False.elim (not_lt_zero hm)
  · intro n ih m hm
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hm) with hlt|heq
    · exact ih m hlt
    · subst m; exact step n ih
 intro n
 exact allBounded (n+1) n (by simp)
lemma model_list_induction (φ:ArithmeticSemiformula Nat 1) (ρ:Nat→M) (P:M→Prop)
 (hP:∀n,φ.Eval ![n] ρ ↔ P n) (zero:P 0)
 (cons:∀a b,P b→P (modelListCons a b)) : ∀n,P n := by
 apply pa_order_induction φ ρ P hP
 intro n ih
 by_cases hn:n=0
 · simpa only [hn] using zero
 · have hp:=pos_iff_ne_zero.mpr hn
   rw [←modelList_reconstruct n hp]
   exact cons _ _ (ih _ (modelListTail_lt n hp))
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelHistorySplice (from ProofSources/ModelHistorySplice.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def spliceFormula (φ ψ:ArithmeticSemiformula Nat 1)
 (app:𝚺ᴬ₁.Semisentence 3) : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (listConsGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (app ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (app ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ψ ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.numeral 0)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (ψ ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))
def SpliceProperty (F G:M→Prop) (n:M) : Prop := ∀s b,
 F (append n (modelListCons s 0)) → G b → b≠0 → modelListHead b=s → G (append n b)
lemma spliceFormula_eval (φ ψ:ArithmeticSemiformula Nat 1) (ρ:Nat→M) (F G:M→Prop)
 (hF:∀n,φ.Eval ![n] ρ ↔ F n) (hG:∀n,ψ.Eval ![n] ρ ↔ G n) (n:M) :
 (spliceFormula φ ψ appendGraph).Eval ![n] ρ ↔ SpliceProperty F G n := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [spliceFormula,SpliceProperty,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,hv,hF,hG,ruleCons_defined.iff,
 append_defined.iff,ruleHead_defined.iff,eq_comm]
 constructor
 · intro h s b; exact h s b _ _ _ rfl rfl rfl
 · intro h s b one u v hone hu hv
   subst one; subst u; subst v
   exact h s b
/-- Genuine model-sized substitution of a rooted history for a matching singleton.
Only the two history predicates need first-order definitions. The edge relation is
shared on nonempty tails; zero-tail roots can differ. -/
lemma history_splice (φ ψ:ArithmeticSemiformula Nat 1) (ρ:Nat→M) (F G:M→Prop)
 (hF:∀n,φ.Eval ![n] ρ ↔ F n) (hG:∀n,ψ.Eval ![n] ρ ↔ G n)
 (R:M→M→Prop)
 (fcons:∀a t,t≠0→(F (modelListCons a t) ↔ F t ∧ R (modelListHead t) a))
 (gcons:∀a t,t≠0→(G (modelListCons a t) ↔ G t ∧ R (modelListHead t) a)) :
 ∀n,SpliceProperty F G n := by
 apply model_list_induction (spliceFormula φ ψ appendGraph) ρ (SpliceProperty F G)
  (spliceFormula_eval φ ψ ρ F G hF hG)
 · intro s b _ hb _ _
   simpa only [append_zero] using hb
 · intro a t ih s b hf hb hb0 hhead
   rw [append_cons] at hf ⊢
   have ht0:=append_ne_zero_right t (cons_ne_zero s 0)
   have parts: F (append t (modelListCons s 0)) ∧
     R (modelListHead (append t (modelListCons s 0))) a := (fcons a _ ht0).mp hf
   apply (gcons a _ (append_ne_zero_right t hb0)).mpr
   refine ⟨ih s b parts.1 hb hb0 hhead,?_⟩
   have hh:modelListHead b=modelListHead (modelListCons s 0) := by
    simpa only [modelListHead_cons] using hhead
   rw [append_head_eq t b (modelListCons s 0) hh]
   exact parts.2
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelCommandHistorySplice (from ProofSources/ModelCommandHistorySplice.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation ZF209.ModelCommands
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def rootedRunFormula (i:Nat) : ArithmeticSemiformula Nat 1 :=
 Rewriting.app (Rew.bind (L:=ℒₒᵣ) ![&i,#0] (fun j=> &(j+2))) runFormula
lemma rootedRunFormula_eval (i:Nat) (ρ:Nat→M) (n:M) :
 (rootedRunFormula i).Eval ![n] ρ ↔ runHistory (ρ i) n := by
 have hv : (fun _:Fin 1=>n)=![n] := by funext j; have hj:j=0:=Subsingleton.elim _ _; subst j; rfl
 rw [rootedRunFormula,Semiformula.eval_rew]
 simpa [Function.comp_def,Matrix.comp_vecCons',hv] using
  runFormula_eval (fun j=>ρ (j+2)) (ρ i) n
lemma runHistory_cons_nonempty (initial a t:M) (ht:t≠0) :
 runHistory initial (modelListCons a t) ↔
 runHistory initial t ∧ codedCommandStep (modelListHead t) a := by
 simp [runHistory,modelTrace_cons,runEdge,ht,cons_ne_zero]
/-- Splice a model-sized command history prefix onto a compatible earlier run.
The resulting history retains the earlier run's actual oldest initial state.
This is history splicing, not concatenation of the variable-arity command words. -/
lemma command_history_splice (first initial n s b:M)
 (hf:runHistory first (append n (modelListCons s 0)))
 (hb:runHistory initial b) (hhead:modelListHead b=s) :
 runHistory initial (append n b) := by
 let ρ:Nat→M := fun i=>if i=0 then first else initial
 have hF:∀z,(rootedRunFormula 0).Eval ![z] ρ ↔ runHistory first z := by
  intro z; simpa [ρ] using rootedRunFormula_eval 0 ρ z
 have hG:∀z,(rootedRunFormula 1).Eval ![z] ρ ↔ runHistory initial z := by
  intro z; simpa [ρ] using rootedRunFormula_eval 1 ρ z
 exact history_splice (rootedRunFormula 0) (rootedRunFormula 1) ρ
  (runHistory first) (runHistory initial) hF hG codedCommandStep
  (runHistory_cons_nonempty first) (runHistory_cons_nonempty initial) n s b hf hb hb.1 hhead
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelCommandHistoryDecompose (from ProofSources/ModelCommandHistoryDecompose.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalConcat
open ZFR.ArithmeticRepresentation ZF209.ModelCommands
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def decomposeFormula (hist:ArithmeticSemiformula Nat 1) (app:𝚺ᴬ₁.Semisentence 3) :
 ArithmeticSemiformula Nat 1 :=
 (@HArrow.hArrow _ _ _ Arrow.instHArrow (hist ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listConsGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.fvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (app ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))
lemma decomposeFormula_eval (initial:M) (n:M) :
 (decomposeFormula (rootedRunFormula 0) appendGraph).Eval ![n] (fun _=>initial) ↔
 (runHistory initial n → ∃p,n=append p (modelListCons initial 0)) := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [decomposeFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',
 Matrix.empty_eq,Empty.eq_elim,hv,rootedRunFormula_eval,ruleCons_defined.iff,append_defined.iff]
lemma runHistory_decompose (initial n:M) (h:runHistory initial n) :
 ∃p,n=append p (modelListCons initial 0) := by
 have all : ∀z:M,runHistory initial z → ∃p,z=append p (modelListCons initial 0) := by
  apply model_list_induction (decomposeFormula (rootedRunFormula 0) appendGraph)
   (fun _=>initial) (fun z=>runHistory initial z→∃p,z=append p (modelListCons initial 0))
   (decomposeFormula_eval initial)
  · intro hz; exact False.elim (hz.1 rfl)
  · intro a t ih hh
    have ht: modelTrace (runEdge initial) t := ((modelTrace_cons _ _ _).mp hh.2).1
    by_cases ht0:t=0
    · subst t
      have ha:a=initial := by
       simpa [runEdge] using ((modelTrace_cons _ _ _).mp hh.2).2
      subst a
      exact ⟨0,(append_zero _).symm⟩
    · obtain ⟨p,hp⟩ := ih ⟨ht0,ht⟩
      refine ⟨modelListCons a p,?_⟩
      rw [append_cons,←hp]
 exact all n h
/-- Compose two arbitrary internally coded runs sharing their boundary state.
No externally finite list or pre-supplied decomposition is needed. -/
lemma command_history_concat (initial mid later earlier:M)
 (hl:runHistory mid later) (he:runHistory initial earlier)
 (hboundary:modelListHead earlier=mid) :
 ∃combined,runHistory initial combined ∧
 modelListHead combined=modelListHead later := by
 obtain ⟨p,hp⟩ := runHistory_decompose mid later hl
 refine ⟨append p earlier,?_,?_⟩
 · apply command_history_splice mid initial p mid earlier
   · simpa only [←hp] using hl
   · exact he
   · exact hboundary
 · rw [hp]
   apply append_head_eq
   simpa only [modelListHead_cons] using hboundary
end ZF209.ModelOperationalConcat
end

section
/-! unit: ModelNativeCommandLift (from ProofSources/ModelNativeCommandLift.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.ModelCommands ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def liftState (n code:M) : State M :=
 commandState 25 n (modelUnpairLeft code) 0 (storeDecode (modelUnpairRight code))
lemma liftState_cfg (n pc:M) (s:Store M) :
 liftState n (commandCfgCode pc s)=commandState 25 n pc 0 s := by
 simp only [liftState,commandCfgCode,modelUnpairLeft_pair,modelUnpairRight_pair,storeDecode_code]
lemma cfg_decode (code:M) : commandCfgCode (modelUnpairLeft code) (storeDecode (modelUnpairRight code))=code := by
 simp only [commandCfgCode,storeCode,storeDecode,modelUnpair_reconstruct]
noncomputable def liftStateGraph : ArithmeticSemiformula Nat 3 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (cfgFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.numeral 25) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))))))))))))))))))
lemma liftStateGraph_eval (ρ:Nat→M) (z n code:M) :
 liftStateGraph.Eval ![z,n,code] ρ ↔ z=stateCode (liftState n code) := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [liftStateGraph,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,
 cfgFormula_eval,stateGraph_eval,numeral_eq_natCast]
 constructor
 · rintro ⟨pc,t,w,d,h,rfl,hz⟩
   simpa only [liftState_cfg,commandState] using hz
 · intro hz
   let s:=storeDecode (modelUnpairRight code)
   refine ⟨modelUnpairLeft code,s.t,s.w,s.d,s.h,?_,?_⟩
   · exact (cfg_decode code).symm
   · exact hz
/-- Explicit remaining native-body contract. SHIFT is already verified; MP/AX
must be supplied by their actual literal-program body proofs. -/
def successBodyContract : Prop := ∀(c:Command M) (n tail:M) (s out:Store M),
 modelCommandEval c s=some out → nativeReaches (bodyEntry c n tail s) (commandState 25 n tail 0 out)
lemma codedStep_native (hc:successBodyContract (M:=M)) (n:M) {before after:M}
 (hs:codedCommandStep before after) : nativeReaches (liftState n before) (liftState n after) := by
 obtain ⟨c,tail,s,out,rfl,rfl,he⟩:=hs
 rw [liftState_cfg,liftState_cfg]
 exact nativeReaches_trans (fetch_coded_command c n tail s) (hc c n tail s out he)
end ZF209.NativeCommands
end

section
/-! unit: ModelNativeCommandHistory (from ProofSources/ModelNativeCommandHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeCommands
open ZF209.NativeSource ZF209.ModelCommands ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano ModelOperationalConcat
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma nativeReaches_refl (s:State M) : nativeReaches s s := by
 intro initial hist hr hh;exact ⟨hist,hr,hh⟩
end ZF209.NativeCommands
end


