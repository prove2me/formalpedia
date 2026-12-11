-- Prove2me | Definitions.hex_81.hex_b7.Def_ZF209Chunk25_g2u
-- name    : ZF209Chunk25_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:35:58.127189+00:00
-- url     : https://prove2.me/theorems/81b70a3a-a4ce-562e-8d75-1c639f7b5038
-- title:
--   ZF209Chunk25_g2u
-- statement:
--   ZF209Chunk25_g2u is a chunk in the ZF209 development, following the published Def_ZF209Chunk24_g2u chunk. It continues the predecessor argument in the cont-26 sequence (exact source well-formedness sentences, context well-formedness and shift graphs).

module

public import Definitions.hex_b3.hex_c1.Def_ZF209Chunk24_g2u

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
/-! unit: ExactSourceWfSentences (from ProofSources/ExactSourceWfSentences.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma sourceWfCodeGraph_defined : 𝚺ᴬ₁.DefinedFunction₁ (modelSourceWfCode (M := M)) sourceWfCodeGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by
  funext i; refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 exact sourceWfCodeGraph_eval _ _)

lemma sourceWfFormula_defined : 𝚺ᴬ₁.DefinedPred (modelSourceWf (M := M)) sourceWfFormula := .mk (by
 intro v
 have hv : v=![v 0] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 rw [hv]
 exact sourceWfFormula_eval _)

instance modelSourceWf_definable : 𝚺ᴬ₁-Predicate (modelSourceWf (M := M)) :=
 sourceWfFormula_defined.to_definable

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextWfStepGraph (from ProofSources/ExactContextWfStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def contextWfBranchGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceWfCodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]) (znthDef ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 5) :> (![]))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]) (znthDef ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 5) :> (![])))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])))))

def contextWfStepGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> (![])))) (contextWfBranchGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma contextWfBranchGraph_eval (z h n a b : M) :
 contextWfBranchGraph.val.Evalb ![z,h,n,a,b] ↔
 (((n=0 ∨ (modelSourceWf a ∧ znth h b=1)) ∧ z=1) ∨
 (¬(n=0 ∨ (modelSourceWf a ∧ znth h b=1)) ∧ z=0)) := by
 simp [contextWfBranchGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,sourceWfCodeGraph_defined.iff,znth_defined.iff,modelSourceWf,eq_comm]
 by_cases h1 : 1=modelSourceWfCode a <;> simp [h1]

lemma contextWfBranchGraph_total : GraphTotalIn (M := M) contextWfBranchGraph := by
 intro v
 have hv : v=![v 0,v 1,v 2,v 3] := by
  funext i; refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 simp only [contextWfBranchGraph_eval]
 by_cases h : v 1=0 ∨ (modelSourceWf (v 2) ∧ znth (v 0) (v 3)=1) <;> simp [h]

noncomputable def modelContextWfStep (h n : M) : M :=
 graphValue contextWfBranchGraph contextWfBranchGraph_total ![h,n,modelListHead n,modelListTail n]

lemma contextWfStepGraph_eval (z h n : M) :
 contextWfStepGraph.val.Evalb ![z,h,n] ↔ z=modelContextWfStep h n := by
 simp [contextWfStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 simp [listHeadGraph_eval,listTailGraph_eval,graphValue_spec contextWfBranchGraph contextWfBranchGraph_total,
   modelContextWfStep]

lemma contextWfStepGraph_total : GraphTotalIn (M := M) contextWfStepGraph := by
 intro v
 have hv : v=![v 0,v 1] := by funext i; refine Fin.cases rfl (fun i => ?_) i; exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 simp only [contextWfStepGraph_eval]
 exact ⟨_,rfl,fun _ h => h⟩

noncomputable def sourceContextWfHistory : PR.Construction M (historyBlueprint contextWfStepGraph) :=
 historyConstruction contextWfStepGraph contextWfStepGraph_total

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextWfModel (from ProofSources/ExactContextWfModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelSourceContextWfCode (n : M) : M :=
 znth ((sourceContextWfHistory (M := M)).result ![] (n+1)) n

def modelSourceContextWf (n : M) : Prop := modelSourceContextWfCode n=1

lemma modelSourceContextWfCode_step (n : M) : modelSourceContextWfCode n =
 modelContextWfStep ((sourceContextWfHistory (M := M)).result ![] n) n := by
 unfold modelSourceContextWfCode
 rw [show sourceContextWfHistory (M := M)=historyConstruction contextWfStepGraph contextWfStepGraph_total from rfl]
 rw [history_last]
 apply (contextWfStepGraph_eval _ _ _).mp
 exact (graphValue_spec contextWfStepGraph contextWfStepGraph_total _ _).mpr rfl

lemma modelSourceContextWfCode_lookup (n w : M) (hi : n<w) :
 znth ((sourceContextWfHistory (M := M)).result ![] w) n=modelSourceContextWfCode n :=
 history_stable contextWfStepGraph contextWfStepGraph_total ![] n (n+1) w (lt_add_one _) (succ_le_iff_lt.mpr hi)

def sourceContextWfCodeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint contextWfStepGraph).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> (![])))) (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))

def sourceContextWfFormula : 𝚺ᴬ₁.Semisentence 1 := .mkSigma (sourceContextWfCodeGraph ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> (![]))))

lemma sourceContextWfCodeGraph_eval (z n : M) : sourceContextWfCodeGraph.val.Evalb ![z,n] ↔ z=modelSourceContextWfCode n := by
 let c := sourceContextWfHistory (M := M)
 simp [sourceContextWfCodeGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 simp [modelSourceContextWfCode]
 rfl

lemma sourceContextWfFormula_eval (n : M) : sourceContextWfFormula.val.Evalb ![n] ↔ modelSourceContextWf n := by
 simp [sourceContextWfFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq]
 have hv : (fun _ : Fin 1 => n)=![n] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 change sourceContextWfCodeGraph.val.Evalb ![1,n] ↔ _
 rw [sourceContextWfCodeGraph_eval]
 exact eq_comm

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextWfEquations (from ProofSources/ExactContextWfEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelSourceContextWf_branch (n : M) :
 contextWfBranchGraph.val.Evalb ![modelSourceContextWfCode n,
 (sourceContextWfHistory (M := M)).result ![] n,n,modelListHead n,modelListTail n] := by
 have h := modelSourceContextWfCode_step n
 exact (graphValue_spec contextWfBranchGraph contextWfBranchGraph_total _ _).mpr h

lemma modelSourceContextWf_raw (n : M) : modelSourceContextWf n ↔
 n=0 ∨ (modelSourceWf (modelListHead n) ∧
 znth ((sourceContextWfHistory (M := M)).result ![] n) (modelListTail n)=1) := by
 have h := (contextWfBranchGraph_eval _ _ _ _ _).mp (modelSourceContextWf_branch n)
 by_cases hp : n=0 ∨ (modelSourceWf (modelListHead n) ∧
   znth ((sourceContextWfHistory (M := M)).result ![] n) (modelListTail n)=1)
 · have hz : modelSourceContextWfCode n=1 := by simpa [hp] using h
   simp [modelSourceContextWf,hz,hp]
 · have hz : modelSourceContextWfCode n=0 := by simpa [hp] using h
   simp [modelSourceContextWf,hz,hp]

lemma modelSourceContextWf_zero : modelSourceContextWf (0:M) :=
 (modelSourceContextWf_raw 0).mpr (Or.inl rfl)

lemma modelSourceContextWf_step (n : M) (hn : 0<n) :
 modelSourceContextWf n ↔ modelSourceWf (modelListHead n) ∧ modelSourceContextWf (modelListTail n) := by
 rw [modelSourceContextWf_raw,modelSourceContextWfCode_lookup _ _ (modelListTail_lt n hn)]
 simp only [ne_of_gt hn,false_or,modelSourceContextWf]

lemma modelSourceContextWf_cons (a b : M) :
 modelSourceContextWf (modelListCons a b) ↔ modelSourceWf a ∧ modelSourceContextWf b := by
 rw [modelSourceContextWf_step _ (by simp [modelListCons]),modelListHead_cons,modelListTail_cons]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextWfNat (from ProofSources/ExactContextWfNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

lemma contextWf_cons_nat (a b : Nat) : sourceContextWf (C209Soundness.cantor a b+1) ↔
 sourceWf a ∧ sourceContextWf b := by
 simp [sourceContextWf,sourceMember,decodeSourceList_cons]

lemma modelSourceContextWf_nat (n : Nat) : modelSourceContextWf n ↔ sourceContextWf n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn : n=0
   · subst n
     have h : sourceContextWf 0 := by simp [sourceContextWf,sourceMember,decodeSourceList_zero]
     exact iff_of_true modelSourceContextWf_zero h
   have hp : 0<n := by omega
   have he := (modelList_reconstruct n hp).symm
   have he' : n=C209Soundness.cantor (modelListHead n) (modelListTail n)+1 := by
     simpa only [modelListCons,modelCantor_nat] using he
   have h := modelSourceContextWf_cons (modelListHead n) (modelListTail n)
   rw [←he,modelSourceWf_nat,ih _ (modelListTail_lt n hp)] at h
   have hcons := contextWf_cons_nat (modelListHead n) (modelListTail n)
   rw [←he'] at hcons
   exact h.trans hcons.symm

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextWfSentences (from ProofSources/ExactContextWfSentences.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma sourceContextWfFormula_defined : 𝚺ᴬ₁.DefinedPred (modelSourceContextWf (M := M)) sourceContextWfFormula := .mk (by
 intro v
 have hv : v=![v 0] := by funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 rw [hv]
 exact sourceContextWfFormula_eval _)

instance modelSourceContextWf_definable : 𝚺ᴬ₁-Predicate (modelSourceContextWf (M := M)) :=
 sourceContextWfFormula_defined.to_definable

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceShiftSentences (from ProofSources/ExactSourceShiftSentences.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma sourceShiftGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelSourceShift (M := M)) sourceShiftGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 exact sourceShiftGraph_eval _ _ _)

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextShiftStepGraph (from ProofSources/ExactContextShiftStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def contextShiftBranchGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)])) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceShiftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 6) :> (![]))))) (listConsGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))

def contextShiftStepGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> (![])))) (contextShiftBranchGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma contextShiftBranchGraph_eval (z h n a b : M) :
 contextShiftBranchGraph.val.Evalb ![z,h,n,a,b] ↔
 (n=0 ∧ z=0) ∨ (n≠0 ∧ z=modelListCons (modelSourceShift 0 a) (znth h b)) := by
 simp [contextShiftBranchGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,sourceShiftGraph_defined.iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 rw [listConsGraph_eval]

lemma contextShiftBranchGraph_total : GraphTotalIn (M := M) contextShiftBranchGraph := by
 intro v
 have hv : v=![v 0,v 1,v 2,v 3] := by
  funext i; refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 simp only [contextShiftBranchGraph_eval]
 by_cases h : v 1=0 <;> simp [h]

noncomputable def modelContextShiftStep (h n : M) : M :=
 graphValue contextShiftBranchGraph contextShiftBranchGraph_total ![h,n,modelListHead n,modelListTail n]

lemma contextShiftStepGraph_eval (z h n : M) :
 contextShiftStepGraph.val.Evalb ![z,h,n] ↔ z=modelContextShiftStep h n := by
 simp [contextShiftStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 simp [listHeadGraph_eval,listTailGraph_eval,graphValue_spec contextShiftBranchGraph contextShiftBranchGraph_total,
   modelContextShiftStep]

lemma contextShiftStepGraph_total : GraphTotalIn (M := M) contextShiftStepGraph := by
 intro v
 have hv : v=![v 0,v 1] := by funext i; refine Fin.cases rfl (fun i => ?_) i; exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 simp only [contextShiftStepGraph_eval]
 exact ⟨_,rfl,fun _ h => h⟩

noncomputable def sourceContextShiftHistory : PR.Construction M (historyBlueprint contextShiftStepGraph) :=
 historyConstruction contextShiftStepGraph contextShiftStepGraph_total

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextShiftModel (from ProofSources/ExactContextShiftModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelSourceContextShift (n : M) : M :=
 znth ((sourceContextShiftHistory (M := M)).result ![] (n+1)) n

lemma modelSourceContextShift_step (n : M) : modelSourceContextShift n =
 modelContextShiftStep ((sourceContextShiftHistory (M := M)).result ![] n) n := by
 unfold modelSourceContextShift
 rw [show sourceContextShiftHistory (M := M)=historyConstruction contextShiftStepGraph contextShiftStepGraph_total from rfl]
 rw [history_last]
 apply (contextShiftStepGraph_eval _ _ _).mp
 exact (graphValue_spec contextShiftStepGraph contextShiftStepGraph_total _ _).mpr rfl

lemma modelSourceContextShift_lookup (n w : M) (hi : n<w) :
 znth ((sourceContextShiftHistory (M := M)).result ![] w) n=modelSourceContextShift n :=
 history_stable contextShiftStepGraph contextShiftStepGraph_total ![] n (n+1) w (lt_add_one _) (succ_le_iff_lt.mpr hi)

def sourceContextShiftGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint contextShiftStepGraph).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> (![])))) (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))

lemma sourceContextShiftGraph_eval (z n : M) : sourceContextShiftGraph.val.Evalb ![z,n] ↔ z=modelSourceContextShift n := by
 let c := sourceContextShiftHistory (M := M)
 simp [sourceContextShiftGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 simp [modelSourceContextShift]
 rfl

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextShiftEquations (from ProofSources/ExactContextShiftEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelSourceContextShift_branch (n : M) :
 contextShiftBranchGraph.val.Evalb ![modelSourceContextShift n,
 (sourceContextShiftHistory (M := M)).result ![] n,n,modelListHead n,modelListTail n] := by
 have h := modelSourceContextShift_step n
 exact (graphValue_spec contextShiftBranchGraph contextShiftBranchGraph_total _ _).mpr h

lemma modelSourceContextShift_zero : modelSourceContextShift (0:M)=0 := by
 have h := (contextShiftBranchGraph_eval _ _ _ _ _).mp (modelSourceContextShift_branch (0:M))
 simpa using h

lemma modelSourceContextShift_cons_step (n : M) (hn : 0<n) :
 modelSourceContextShift n=modelListCons (modelSourceShift 0 (modelListHead n))
   (modelSourceContextShift (modelListTail n)) := by
 have h := (contextShiftBranchGraph_eval _ _ _ _ _).mp (modelSourceContextShift_branch n)
 have he : modelSourceContextShift n=modelListCons (modelSourceShift 0 (modelListHead n))
   (znth ((sourceContextShiftHistory (M := M)).result ![] n) (modelListTail n)) := by
   simpa [ne_of_gt hn] using h
 rw [modelSourceContextShift_lookup _ _ (modelListTail_lt n hn)] at he
 exact he

lemma modelSourceContextShift_cons (a b : M) :
 modelSourceContextShift (modelListCons a b)=modelListCons (modelSourceShift 0 a) (modelSourceContextShift b) := by
 rw [modelSourceContextShift_cons_step _ (by simp [modelListCons]),modelListHead_cons,modelListTail_cons]

end ZFR.ArithmeticRepresentation
end


