-- Prove2me | Definitions.hex_9a.hex_79.Def_ZF209Chunk28_g2u
-- name    : ZF209Chunk28_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:47:53.552821+00:00
-- url     : https://prove2.me/theorems/9a79e66d-8bcc-5ab6-9637-df595cfdac13
-- title:
--   ZF209Chunk28_g2u
-- statement:
--   ZF209Chunk28_g2u is a chunk in the ZF209 development, successor of the published ZF209Chunk27_g2u chunk. It develops exact member predicates, exact row coding graphs, literal source code model alignment, and exact definability.

module

public import Definitions.hex_87.hex_b3.Def_ZF209Chunk27_g2u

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
/-! unit: ExactMemberPredicate (from ProofSources/ExactMemberPredicate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

/-- Prove substitution semantics before instantiating the large concrete graph. -/
def memberOutputOne (φ : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (φ ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma memberOutputOne_eval (φ : 𝚺ᴬ₁.Semisentence 3) (x n : M) :
 (memberOutputOne φ).val.Evalb ![x,n] ↔ φ.val.Evalb ![1,x,n] := by
 simp [memberOutputOne,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq]
 have hv : (fun _ : Fin 1 => n)=![n] := by
   funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 rw [hv]

def memberFormula : 𝚺ᴬ₁.Semisentence 2 := memberOutputOne memberCodeGraph

lemma memberFormula_eval (x n : M) : memberFormula.val.Evalb ![x,n] ↔ modelMember x n := by
 change (memberOutputOne memberCodeGraph).val.Evalb ![x,n] ↔ modelMemberCode x n=1
 rw [memberOutputOne_eval,memberCodeGraph_eval]
 exact eq_comm

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactRowCodingGraphs (from ProofSources/ExactRowCodingGraphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma rowCantor_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelCantor (M := M)) exactCantorGraph := .mk (by
 intro v
 simp only [exactCantorGraph]
 simp
 change 2*v 0=(v 1+v 2)*((v 1+v 2)+1)+2*v 2 ↔ v 0=modelCantor (v 1) (v 2)
 exact ⟨modelCantor_unique _ _ _,fun h => h ▸ modelCantor_equation _ _⟩)
noncomputable def modelSequent (g a : M) := modelCantor 0 (modelCantor g a)
noncomputable def modelBranches (g a b c : M) := modelCantor 1 (modelCantor g (modelCantor a (modelCantor b c)))
def sequentGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (exactCantorGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> (![])))))))
def branchesGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
 (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (exactCantorGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> (![])))))))))))
lemma sequentGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelSequent (M := M)) sequentGraph := .mk (by
 intro v
 simp [sequentGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,rowCantor_defined.iff,modelSequent])
lemma modelSequent_nat (g a : Nat) : modelSequent g a=sourceSequent g a := by simp [modelSequent,sourceSequent,modelCantor_nat]
lemma modelBranches_nat (g a b c : Nat) : modelBranches g a b c=sourceBranches g a b c := by simp [modelBranches,sourceBranches,modelCantor_nat]
end ZFR.ArithmeticRepresentation
end

section
/-! unit: LiteralSourceCodeModelAlignment (from ProofSources/LiteralSourceCodeModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalNode_modelSourceNode (t a b : M) : t181 t a b=modelSourceNode t a b := by
 simp [t181,literalPair_modelCantor,t37,t36,t35,t34,t33,t32,t31,t30,t29,t28,t44,t45,modelSourceNode] <;> norm_num
lemma literalSequent_modelSequent (g a : M) : t247 g a=modelSequent g a := by
 simp only [t247,literalPair_modelCantor,t28,modelSequent]
lemma literalBranches_modelBranches (g a b c : M) : t248 g a b c=modelBranches g a b c := by
 simp [t248,literalPair_modelCantor,t30,t29,t28,modelBranches] <;> norm_num
lemma literalMem_modelNode (a b : M) : t182 a b=modelSourceNode 1 a b := by
 simp [t182,literalNode_modelSourceNode,t30,t29,t28] <;> norm_num
lemma literalEq_modelNode (a b : M) : t183 a b=modelSourceNode 2 a b := by
 simp [t183,literalNode_modelSourceNode,t31,t30,t29,t28] <;> norm_num
lemma literalAnd_modelNode (a b : M) : t184 a b=modelSourceNode 3 a b := by
 simp [t184,literalNode_modelSourceNode,t32,t31,t30,t29,t28] <;> norm_num
lemma literalOr_modelNode (a b : M) : t185 a b=modelSourceNode 4 a b := by
 simp [t185,literalNode_modelSourceNode,t33,t32,t31,t30,t29,t28] <;> norm_num
lemma literalImp_modelNode (a b : M) : t186 a b=modelSourceNode 5 a b := by
 simp [t186,literalNode_modelSourceNode,t34,t33,t32,t31,t30,t29,t28] <;> norm_num
lemma literalAll_modelNode (a : M) : t187 a=modelSourceNode 6 a 0 := by
 simp [t187,literalNode_modelSourceNode,t35,t34,t33,t32,t31,t30,t29,t28] <;> norm_num
lemma literalEx_modelNode (a : M) : t188 a=modelSourceNode 7 a 0 := by
 simp [t188,literalNode_modelSourceNode,t36,t35,t34,t33,t32,t31,t30,t29,t28] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ExactRowWfFormula (from ProofSources/ExactRowWfFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma branchesGraph_defined : 𝚺ᴬ₁.Defined (fun v : Fin 5 → M => v 0=modelBranches (v 1) (v 2) (v 3) (v 4)) branchesGraph := .mk (by
 intro v
 simp [branchesGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,rowCantor_defined.iff,modelBranches])

def rowWfFormula : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceContextWfFormula ⇜ ((Semiterm.bvar 1) :> (![]))) (sourceWfFormula ⇜ ((Semiterm.bvar 0) :> (![]))))))) (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (branchesGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceContextWfFormula ⇜ ((Semiterm.bvar 3) :> (![]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceWfFormula ⇜ ((Semiterm.bvar 2) :> (![]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceWfFormula ⇜ ((Semiterm.bvar 1) :> (![]))) (sourceWfFormula ⇜ ((Semiterm.bvar 0) :> (![]))))))))))))
def modelRowWf (r : M) : Prop :=
 (∃ g a, r=modelSequent g a ∧ modelSourceContextWf g ∧ modelSourceWf a) ∨
 (∃ g a b c, r=modelBranches g a b c ∧ modelSourceContextWf g ∧ modelSourceWf a ∧ modelSourceWf b ∧ modelSourceWf c)
lemma rowWfFormula_defined : 𝚺ᴬ₁.DefinedPred (modelRowWf (M:=M)) rowWfFormula := .mk (by
 intro v
 simp [rowWfFormula,modelRowWf,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 sequentGraph_defined.iff,branchesGraph_defined.iff,sourceContextWfFormula_defined.iff,sourceWfFormula_defined.iff])
lemma modelRowWf_nat (r : Nat) : modelRowWf r ↔ sourceRowWf r := by
 simp only [modelRowWf,modelSequent_nat,modelBranches_nat,modelSourceContextWf_nat,modelSourceWf_nat]
 constructor
 · rintro (⟨g,a,rfl,hg,ha⟩|⟨g,a,b,c,rfl,hg,ha,hb,hc⟩)
   · simpa [sourceRowWf,sourceSequent,sourceUnpair_pair] using And.intro hg ha
   · simpa [sourceRowWf,sourceBranches,sourceUnpair_pair] using And.intro hg (And.intro ha (And.intro hb hc))
 · intro h
   unfold sourceRowWf at h
   dsimp only at h
   split at h
   · rename_i hz
     left
     refine ⟨_,_,?_,h⟩
     unfold sourceSequent
     rw [C209Soundness.unpair_spec,←hz,C209Soundness.unpair_spec]
   · rename_i hn
     right
     obtain ⟨h1,hg,ha,hb,hc⟩ := h
     refine ⟨_,_,_,_,?_,hg,ha,hb,hc⟩
     unfold sourceBranches
     rw [C209Soundness.unpair_spec,C209Soundness.unpair_spec,C209Soundness.unpair_spec,←h1,C209Soundness.unpair_spec]
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactBaseFormula (from ProofSources/ExactBaseFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma ruleNode_defined : 𝚺ᴬ₁.DefinedFunction₃ (modelSourceNode (M := M)) sourceNodeGraph := .mk (by
 intro v
 simp [sourceNodeGraph,modelCantor_defined.iff,modelSourceNode,numeral_eq_natCast])
lemma ruleMember_defined : 𝚺ᴬ₁.DefinedRel (modelMember (M := M)) memberFormula := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by
   funext j; refine Fin.cases ?_ (fun j => ?_) j
   · rfl
   · have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 rw [hv]; exact memberFormula_eval _ _)
def baseFormula : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (rowWfFormula ⇜ ((Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (memberFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 4) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![])))))) (sequentGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 0) :> (![]))))))))))))))))
def modelBase (r : M) := modelRowWf r ∧
 ((∃ g a, r=modelSequent g a ∧ modelMember a g) ∨
  ∃ g a b, r=modelSequent g (modelSourceNode 5 (modelSourceNode 5 (modelSourceNode 5 a b) a) a))
lemma baseFormula_defined : 𝚺ᴬ₁.DefinedPred (modelBase (M:=M)) baseFormula := .mk (by
 intro v
 simp [baseFormula,modelBase,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 rowWfFormula_defined.iff,sequentGraph_defined.iff,ruleMember_defined.iff,ruleNode_defined.iff,numeral_eq_natCast])
lemma baseFormula_eval (r : M) : baseFormula.val.Evalb ![r] ↔ modelBase r := baseFormula_defined.iff
lemma baseFormula_nat (r : Nat) : baseFormula.val.Evalb ![r] ↔ sourceBase r := by
 rw [baseFormula_eval]
 simp only [modelBase,sourceBase,modelRowWf_nat,modelSequent_nat,modelMember_nat,modelSourceNode_nat]
 rfl
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactBinaryFormula (from ProofSources/ExactBinaryFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma ruleCons_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelListCons (M:=M)) listConsGraph := .mk (by
 intro v; simp [listConsGraph,modelCantor_defined.iff,modelListCons])
def binaryFormula : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (rowWfFormula ⇜ ((Semiterm.bvar 2) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![])))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![])))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listConsGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listConsGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (branchesGraph ⇜ ((Semiterm.bvar 8) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 7) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![]))))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 7) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> (![]))))) (branchesGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))))))))))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.numeral 7) :> ((Semiterm.bvar 5) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceContextShiftGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listConsGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceShiftGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 9) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 7) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 3) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 8) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))))))))))))))
def modelBinary (p q r : M) := modelRowWf r ∧ (
 (∃ g a b, r=modelSequent g b ∧ p=modelSequent g (modelSourceNode 5 a b) ∧ q=modelSequent g a) ∨
 (∃ g a b, r=modelSequent g (modelSourceNode 3 a b) ∧ p=modelSequent g a ∧ q=modelSequent g b) ∨
 (∃ g a b c, r=modelBranches g a b c ∧ p=modelSequent (modelListCons a g) c ∧ q=modelSequent (modelListCons b g) c) ∨
 (∃ g a b c, r=modelSequent g c ∧ p=modelSequent g (modelSourceNode 4 a b) ∧ q=modelBranches g a b c) ∨
 (∃ g a c, r=modelSequent g c ∧ p=modelSequent g (modelSourceNode 7 a 0) ∧ q=modelSequent (modelListCons a (modelSourceContextShift g)) (modelSourceShift 0 c)))
lemma binaryFormula_defined : 𝚺ᴬ₁.Defined (fun v : Fin 3 → M => modelBinary (v 0) (v 1) (v 2)) binaryFormula := .mk (by
 intro v
 simp [binaryFormula,modelBinary,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 rowWfFormula_defined.iff,sequentGraph_defined.iff,branchesGraph_defined.iff,ruleNode_defined.iff,ruleCons_defined.iff,sourceContextShiftGraph_defined.iff,sourceShiftGraph_defined.iff,numeral_eq_natCast])
lemma binaryFormula_eval (p q r : M) : binaryFormula.val.Evalb ![p,q,r] ↔ modelBinary p q r := binaryFormula_defined.iff
lemma binaryFormula_nat (p q r : Nat) : binaryFormula.val.Evalb ![p,q,r] ↔ sourceBinary p q r := by
 rw [binaryFormula_eval]
 simp only [modelBinary,sourceBinary,modelRowWf_nat,modelSequent_nat,modelBranches_nat,modelSourceNode_nat,modelSourceContextShift_nat,modelSourceShift_nat,modelListCons,modelCantor_nat,sourceCons]
 rfl
end ZFR.ArithmeticRepresentation
end

section
/-! unit: UnaryRuleFormulaTemplate (from ProofSources/UnaryRuleFormulaTemplate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
/-- Syntax composition only; exact weakening predicate is an explicit argument. -/
def unaryFormulaWith (sub : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (rowWfFormula ⇜ ((Semiterm.bvar 1) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listConsGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![]))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> (![])))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![]))))) (sub ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceContextShiftGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 3) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceSubstGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))))))))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 7) :> ((Semiterm.bvar 3) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceSubstGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (sequentGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> (![])))))))))))))))))))))))
def modelUnaryWith (sub : M → M → Prop) (p r : M) := modelRowWf r ∧ (
 (∃ g a b, r=modelSequent g (modelSourceNode 5 a b) ∧ p=modelSequent (modelListCons a g) b) ∨
 (∃ g a, r=modelSequent g a ∧ p=modelSequent g 0) ∨
 (∃ g a b, r=modelSequent g a ∧ p=modelSequent g (modelSourceNode 3 a b)) ∨
 (∃ g a b, r=modelSequent g b ∧ p=modelSequent g (modelSourceNode 3 a b)) ∨
 (∃ g a b, r=modelSequent g (modelSourceNode 4 a b) ∧ p=modelSequent g a) ∨
 (∃ g a b, r=modelSequent g (modelSourceNode 4 a b) ∧ p=modelSequent g b) ∨
 (∃ g h a, r=modelSequent h a ∧ p=modelSequent g a ∧ sub g h) ∨
 (∃ g a, r=modelSequent g (modelSourceNode 6 a 0) ∧ p=modelSequent (modelSourceContextShift g) a) ∨
 (∃ g a t, r=modelSequent g (modelSourceSubst 0 t a) ∧ p=modelSequent g (modelSourceNode 6 a 0)) ∨
 (∃ g a t, r=modelSequent g (modelSourceNode 7 a 0) ∧ p=modelSequent g (modelSourceSubst 0 t a)))
lemma unaryFormulaWith_defined (sub : 𝚺ᴬ₁.Semisentence 2) (rel : M → M → Prop)
 (hs : 𝚺ᴬ₁.DefinedRel rel sub) : 𝚺ᴬ₁.DefinedRel (modelUnaryWith rel) (unaryFormulaWith sub) := .mk (by
 intro v
 simp [unaryFormulaWith,modelUnaryWith,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 rowWfFormula_defined.iff,sequentGraph_defined.iff,ruleNode_defined.iff,ruleCons_defined.iff,sourceContextShiftGraph_defined.iff,sourceSubstGraph_defined.iff,hs.iff,numeral_eq_natCast])
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactMemberDefinability (from ProofSources/ExactMemberDefinability.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma memberCodeGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelMemberCode (M := M)) memberCodeGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact memberCodeGraph_eval _ _ _)

lemma memberFormula_defined : 𝚺ᴬ₁.DefinedRel (modelMember (M := M)) memberFormula := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact memberFormula_eval _ _)

instance modelMember_definable : 𝚺ᴬ₁-Relation (modelMember (M := M)) :=
 memberFormula_defined.to_definable

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextSubStepGraph (from ProofSources/ExactContextSubStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def contextSubStepGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)])) (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberCodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 1)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 0)])))))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma contextSubStepGraph_eval (z s g h : M) : contextSubStepGraph.val.Evalb ![z,s,g,h] ↔
 (g=0 ∧ z=1) ∨ (g≠0 ∧
 ((modelMember (modelListHead g) h ∧ znth s (modelListTail g)=1 ∧ z=1) ∨
 (¬(modelMember (modelListHead g) h ∧ znth s (modelListTail g)=1) ∧ z=0))) := by
 simp [contextSubStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,memberCodeGraph_defined.iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
  funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp [listHeadGraph_eval,listTailGraph_eval,modelMember,eq_comm]
 <;> tauto

lemma contextSubStepGraph_total : GraphTotalIn (M := M) contextSubStepGraph := by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 simp only [contextSubStepGraph_eval]
 by_cases hg : v 1=0
 · simp [hg]
 · by_cases hm : modelMember (modelListHead (v 1)) (v 2) <;>
   by_cases ht : znth (v 0) (modelListTail (v 1))=1 <;> simp [hg,hm,ht]

noncomputable def contextSubHistory : PR.Construction M (historyBlueprint contextSubStepGraph) :=
 historyConstruction contextSubStepGraph contextSubStepGraph_total
noncomputable def modelContextSubCode (g h : M) : M := znth (contextSubHistory.result ![h] (g+1)) g
def modelContextSub (g h : M) : Prop := modelContextSubCode g h=1

lemma modelContextSub_step (g h : M) : contextSubStepGraph.val.Evalb
 ![modelContextSubCode g h, contextSubHistory.result ![h] g,g,h] := by
 unfold modelContextSubCode contextSubHistory
 rw [history_last]
 exact (graphValue_spec contextSubStepGraph contextSubStepGraph_total _ _).mpr rfl

lemma modelContextSub_lookup (g h w : M) (hg : g<w) :
 znth (contextSubHistory.result ![h] w) g=modelContextSubCode g h :=
 history_stable contextSubStepGraph contextSubStepGraph_total ![h] g (g+1) w
   (lt_add_one _) (succ_le_iff_lt.mpr hg)

lemma modelContextSubCode_zero (h : M) : modelContextSubCode 0 h=1 := by
 have hx := (contextSubStepGraph_eval _ _ _ _).mp (modelContextSub_step 0 h)
 simpa using hx

lemma modelContextSub_cons (a b h : M) : modelContextSub (modelListCons a b) h ↔
 modelMember a h ∧ modelContextSub b h := by
 have hx := (contextSubStepGraph_eval _ _ _ _).mp (modelContextSub_step (modelListCons a b) h)
 have hn : 0<modelListCons a b := by simp [modelListCons]
 have hb : b<modelListCons a b := by
  have hh := modelListTail_lt (modelListCons a b) hn
  simpa only [modelListTail_cons] using hh
 rw [modelListHead_cons,modelListTail_cons,modelContextSub_lookup b h _ hb] at hx
 have hx' := hx.resolve_left (by rintro ⟨hz,_⟩; exact (ne_of_gt hn) hz)
 unfold modelContextSub
 rcases hx'.2 with ⟨hm,ht,hz⟩|⟨hm,hz⟩
 · simp [hz,hm,ht]
 · simp [hz,hm]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextSubCodeGraph (from ProofSources/ExactContextSubCodeGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def contextSubCodeGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint contextSubStepGraph).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 3) :> (![]))))) (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))

lemma contextSubCodeGraph_eval (z n x : M) : contextSubCodeGraph.val.Evalb ![z,n,x] ↔ z=modelContextSubCode n x := by
 let c := contextSubHistory (M := M)
 simp [contextSubCodeGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 change z=znth (c.result ![x] (n+1)) n ↔ z=modelContextSubCode n x
 rfl

end ZFR.ArithmeticRepresentation
end


