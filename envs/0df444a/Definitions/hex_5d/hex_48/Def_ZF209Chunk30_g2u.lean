-- Prove2me | Definitions.hex_5d.hex_48.Def_ZF209Chunk30_g2u
-- name    : ZF209Chunk30_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:54:43.580099+00:00
-- url     : https://prove2.me/theorems/5d48e3ab-0c65-52d9-8d33-a325b01e3ce7
-- title:
--   ZF209Chunk30_g2u
-- statement:
--   ZF209Chunk30_g2u is a chunk in the ZF209 development, following the published Def_ZF209Chunk29_g2u chunk. It continues the predecessor argument in the staged cont-26 sequence.

module

public import Definitions.hex_e8.hex_0d.Def_ZF209Chunk29_g2u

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
/-! unit: ExactAllPrefixEquations (from ProofSources/ExactAllPrefixEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open C209Soundness

theorem allNode_polynomial (a : Nat) : sourceNode 6 a 0=4*(a*(a+1))+6 := by
 have hr : a%2=0 ∨ a%2=1 := by omega
 have hm : (a*(a+1))%2=0 := by
   rcases hr with h|h <;> simp [Nat.mul_mod,Nat.add_mod,h]
 have he := Nat.mod_add_div (a*(a+1)) 2
 simp only [hm,Nat.zero_add] at he
 unfold sourceNode cantor
 simp only [Nat.add_zero]
 omega

def allPrefixBlueprint : PR.Blueprint 1 where
 zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])
 succ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])]), (Semiterm.numeral 6)])])

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def allPrefixConstruction : PR.Construction M allPrefixBlueprint where
 zero := fun v => v 0
 succ := fun _ _ z => 4*(z*(z+1))+6
 zero_defined := .mk (by intro v; simp [allPrefixBlueprint,numeral_eq_natCast])
 succ_defined := .mk (by intro v; simp [allPrefixBlueprint,numeral_eq_natCast])

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem allPrefix_result_exact (n a : Nat) :
 (allPrefixConstruction (M := Nat)).result ![a] n=numericAllPrefix n a := by
 induction n with
 | zero => rw [PR.Construction.result_zero]; rfl
 | succ n ih =>
   rw [PR.Construction.result_succ]
   change 4*((allPrefixConstruction (M := Nat)).result ![a] n *
     ((allPrefixConstruction (M := Nat)).result ![a] n+1))+6=_
   rw [ih,←allNode_polynomial]
   rfl

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSchemaConstructorGraphs (from ProofSources/ExactSchemaConstructorGraphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
noncomputable def modelNumericSeparation (b : M) : M := (modelSourceNode 6 (modelSourceNode 7 (modelSourceNode 6 (modelSourceNode 3 (modelSourceNode 5 (modelSourceNode 1 0 1) (modelSourceNode 3 (modelSourceNode 1 0 2) b)) (modelSourceNode 5 (modelSourceNode 3 (modelSourceNode 1 0 2) b) (modelSourceNode 1 0 1))) 0) 0) 0)
def numericSeparationGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 10) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 9) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 2) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 8) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 9) :> ((Semiterm.bvar 12) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 7) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 10) :> ((Semiterm.bvar 8) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 2) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 12) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 3) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 7) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> (![])))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 11) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> (![]))))))))))))))))))))))))))))
lemma numericSeparationGraph_eval (z b : M) : numericSeparationGraph.val.Evalb ![z,b] ↔ z=modelNumericSeparation b := by
 simp [numericSeparationGraph,modelNumericSeparation,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,ruleNode_defined.iff,numeral_eq_natCast]
lemma modelNumericSeparation_nat (b : Nat) : modelNumericSeparation b=numericSeparation b := by
 simp only [modelNumericSeparation,modelSourceNode_nat,numericSeparation,numericIff,numericFunctionality]
 rfl
noncomputable def modelNumericReplacement (a b c : M) : M := (modelSourceNode 5 (modelSourceNode 6 (modelSourceNode 6 (modelSourceNode 6 (modelSourceNode 5 a (modelSourceNode 5 b (modelSourceNode 2 1 0))) 0) 0) 0) (modelSourceNode 6 (modelSourceNode 7 (modelSourceNode 6 (modelSourceNode 3 (modelSourceNode 5 (modelSourceNode 1 0 1) (modelSourceNode 7 (modelSourceNode 3 (modelSourceNode 1 0 3) c) 0)) (modelSourceNode 5 (modelSourceNode 7 (modelSourceNode 3 (modelSourceNode 1 0 3) c) 0) (modelSourceNode 1 0 1))) 0) 0) 0))
def numericReplacementGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 19) :> ((Semiterm.numeral 2) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 18) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 22) :> ((Semiterm.bvar 19) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 17) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 21) :> ((Semiterm.bvar 18) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 16) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 17) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 15) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 16) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 14) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 15) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 13) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 12) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 3) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 11) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 12) :> ((Semiterm.bvar 23) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 10) :> ((Semiterm.numeral 7) :> ((Semiterm.bvar 11) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 9) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 13) :> ((Semiterm.bvar 10) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 8) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 3) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 7) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 23) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 6) :> ((Semiterm.numeral 7) :> ((Semiterm.bvar 7) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.numeral 1) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 5) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.numeral 3) :> ((Semiterm.bvar 9) :> ((Semiterm.bvar 4) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 3) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 7) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceNodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 6) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> (![])))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 20) :> ((Semiterm.numeral 5) :> ((Semiterm.bvar 14) :> ((Semiterm.bvar 0) :> (![]))))))))))))))))))))))))))))))))))))))))))))))
lemma numericReplacementGraph_eval (z a b c : M) : numericReplacementGraph.val.Evalb ![z,a,b,c] ↔ z=modelNumericReplacement a b c := by
 simp [numericReplacementGraph,modelNumericReplacement,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,ruleNode_defined.iff,numeral_eq_natCast]
lemma modelNumericReplacement_nat (a b c : Nat) : modelNumericReplacement a b c=numericReplacement a b c := by
 simp only [modelNumericReplacement,modelSourceNode_nat,numericReplacement,numericIff,numericFunctionality]
 rfl
end ZFR.ArithmeticRepresentation
end

section
/-! unit: LiteralSchemaCodeModelAlignment (from ProofSources/LiteralSchemaCodeModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZFR ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalFixed196_model : (t196 (M:=M))=modelFixedFormula fixedRefl := by
 simp [t196,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedRefl,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed197_model : (t197 (M:=M))=modelFixedFormula fixedSym := by
 simp [t197,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedSym,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed198_model : (t198 (M:=M))=modelFixedFormula fixedTrans := by
 simp [t198,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedTrans,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed199_model : (t199 (M:=M))=modelFixedFormula fixedEqElem := by
 simp [t199,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedEqElem,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed200_model : (t200 (M:=M))=modelFixedFormula fixedExt := by
 simp [t200,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedExt,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed201_model : (t201 (M:=M))=modelFixedFormula fixedEmpty := by
 simp [t201,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedEmpty,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed202_model : (t202 (M:=M))=modelFixedFormula fixedPair := by
 simp [t202,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedPair,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed203_model : (t203 (M:=M))=modelFixedFormula fixedUnion := by
 simp [t203,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedUnion,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed204_model : (t204 (M:=M))=modelFixedFormula fixedPower := by
 simp [t204,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedPower,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed205_model : (t205 (M:=M))=modelFixedFormula fixedOmega := by
 simp [t205,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedOmega,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixed206_model : (t206 (M:=M))=modelFixedFormula fixedFoundation := by
 simp [t206,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelFixedFormula,fixedFoundation,t180,t32,t31,t30,t29,t28] <;> norm_num
lemma literalCons_modelListCons (a b : M) : t131 a b=modelListCons a b := by
 simp [t131,t29,literalPair_modelCantor,modelListCons]
lemma literalIff_model (a b : M) : t219 a b=modelSourceNode 3 (modelSourceNode 5 a b) (modelSourceNode 5 b a) := by
 simp only [t219,literalAnd_modelNode,literalImp_modelNode]
lemma literalSeparation_model (a : M) : t220 a=modelNumericSeparation a := by
 simp [t220,literalIff_model,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelNumericSeparation,t31,t30,t29,t28] <;> norm_num
lemma literalReplacement_model (a b c : M) : t222 a b c=modelNumericReplacement a b c := by
 simp [t222,t221,literalIff_model,literalMem_modelNode,literalEq_modelNode,literalAnd_modelNode,literalOr_modelNode,literalImp_modelNode,literalAll_modelNode,literalEx_modelNode,modelNumericReplacement,t32,t31,t30,t29,t28] <;> norm_num
lemma literalFixedAxiom_iff (z : M) : (t295 z ∨ z=t206) ↔ modelFixedAxiom z := by
 classical
 simp [t295,t4,t1,t0,t10,imp_iff_not_or,or_assoc,literalFixed196_model,literalFixed197_model,literalFixed198_model,literalFixed199_model,literalFixed200_model,literalFixed201_model,literalFixed202_model,literalFixed203_model,literalFixed204_model,literalFixed205_model,literalFixed206_model,modelFixedAxiom,fixedAxiomList]
end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralFiniteRuleModelAlignment (from ProofSources/LiteralFiniteRuleModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalAnd_iff (p q : Prop) : t2 p q ↔ p ∧ q := by simp [t2,t1,t0]
lemma literalOr_iff (p q : Prop) : t4 p q ↔ p ∨ q := by simp [t4,t1,t0,or_iff_not_imp_left]
lemma literalExists_iff (p : M → Prop) : t9 p ↔ ∃x,p x := by simp [t9,t1,t8]
/-- Conditional structural bridge: actual row and membership interpretation remain explicit. -/
lemma literalBase_modelBase
 (hrow : ∀r:M, t249 r ↔ modelRowWf r)
 (hmem : ∀a g:M, t144 a g ↔ modelMember a g) (r : M) :
 t270 r ↔ modelBase r := by
 simp only [t270,literalAnd_iff,literalOr_iff,hrow,t257,t258,literalExists_iff,t10,
 literalSequent_modelSequent,hmem,literalImp_modelNode,modelBase]
lemma literalUnary_modelUnary
 (hrow : ∀r:M, t249 r ↔ modelRowWf r)
 (hsub : ∀g h:M, t246 g h ↔ modelContextSub g h)
 (hshift : ∀g:M, t251 g = modelSourceContextShift g)
 (hsubst : ∀d r n:M, t255 d r n = modelSourceSubst d r n)
 (p r : M) : (t271 r p ∨ t280 r p) ↔ modelUnary p r := by
 simp only [t271,t280,literalAnd_iff,literalOr_iff,hrow,t259,t260,t261,t262,t263,t264,t269,t276,t277,t278,
 literalExists_iff,t10,literalSequent_modelSequent,literalCons_modelListCons,literalImp_modelNode,
 literalAnd_modelNode,literalOr_modelNode,literalAll_modelNode,literalEx_modelNode,hsub,hshift,hsubst,t180,t28,
 modelUnary,modelUnaryWith]
 simp only [←and_or_left,or_assoc]
lemma literalBinary_modelBinary
 (hrow : ∀r:M, t249 r ↔ modelRowWf r)
 (hcontext : ∀g:M, t251 g = modelSourceContextShift g)
 (hshift : ∀d n:M, t213 d n = modelSourceShift d n)
 (p q r : M) : (t272 r p q ∨ t281 r p q) ↔ modelBinary p q r := by
 simp only [t272,t281,literalAnd_iff,literalOr_iff,hrow,t265,t266,t267,t268,t279,literalExists_iff,t10,
 literalSequent_modelSequent,literalBranches_modelBranches,literalCons_modelListCons,
 literalImp_modelNode,literalAnd_modelNode,literalOr_modelNode,literalEx_modelNode,hcontext,hshift,t28,modelBinary]
 simp only [←and_or_left,or_assoc]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralPsetBinaryCertificate (from ProofSources/ModelLiteralPsetBinaryCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Both the member and set code are bound arithmetic arguments. -/
def literalPsetBinaryFormula : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (mm0BetaMembershipFormula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))
lemma literalPsetBinaryFormula_eval (e : Nat → M) (k s : M) :
 literalPsetBinaryFormula.Eval ![k,s] e ↔ t109 s k := by
 have hl (b s : M) : unpairLeftGraph.val.Evalb ![b,s] ↔ b=modelUnpairLeft s :=
  graphValue_spec unpairLeftGraph unpairLeftGraph_total b ![s]
 have hr (c s : M) : unpairRightGraph.val.Evalb ![c,s] ↔ c=modelUnpairRight s :=
  graphValue_spec unpairRightGraph unpairRightGraph_total c ![s]
 simp [literalPsetBinaryFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
 Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 change (∃b,unpairLeftGraph.val.Evalb ![b,s] ∧ ∃c,unpairRightGraph.val.Evalb ![c,s] ∧ mm0BetaMembershipFormula.Eval ![k,b,c] e) ↔ _
 simp only [hl,hr,exists_eq_left,mm0BetaMembership_eval]
 exact (literalPset_unpair s k).symm

def literalPsetApplicationPredicate : ArithmeticSemiformula Nat 3 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (literalPsetBinaryFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![]))))))
lemma literalPsetApplicationPredicate_eval (e : Nat → M) (y x s : M) :
 literalPsetApplicationPredicate.Eval ![y,x,s] e ↔ t109 s (t63 x y) := by
 simp [literalPsetApplicationPredicate,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 change (∃p,literalPairGraph.Eval ![p,x,y] e ∧ literalPsetBinaryFormula.Eval ![p,s] e) ↔ _
 simp only [literalPairGraph_eval,literalPsetBinaryFormula_eval,exists_eq_left]

def literalPsetApplication_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t84 (t109 (v 1)) (v 0)) := by
 let p : FormulaCertificate e 3 (fun v=>t109 (v 2) (t63 (v 1) (v 0))) := {
  formula := literalPsetApplicationPredicate
  correct := by
   intro v
   have hv : ![v 0,v 1,v 2]=v := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
   rw [←hv]
   exact (literalPsetApplicationPredicate_eval e (v 0) (v 1) (v 2)).symm }
 exact FunctionGraphCertificate.ofDescription p
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralRecursionCertificate (from ProofSources/ModelLiteralRecursionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalPsetApplicationGraph : ArithmeticSemiformula Nat 3 :=
 descriptionGraph literalPsetApplicationPredicate
lemma literalPsetApplicationGraph_eval (e : Nat → M) (y x s : M) :
 literalPsetApplicationGraph.Eval ![y,x,s] e ↔ y=t84 (t109 s) x :=
 (literalPsetApplication_certificate e).correct ![x,s] y
/-- Free parameter zero is the initial value. The function graph retains its original free assignment. -/
def literalRecHistoryFormula (app : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.fvar 0) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 3)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 3) :> (![]))))) (app ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))))))))))
lemma literalRecHistoryFormula_eval {e : Nat → M} {A : M → Prop}
 (g : FunctionGraphCertificate e 1 (fun v=>t84 A (v 0))) (y n : M) :
 (literalRecHistoryFormula g.formula).Eval ![y,n] e ↔
 ∃s,t84 (t109 s) 0=e 0 ∧ t84 (t109 s) n=y ∧
 ∀k,k<n → t84 (t109 s) (k+1)=t84 A (t84 (t109 s) k) := by
 have hg (z x : M) : g.formula.Eval ![z,x] e ↔ z=t84 A x := g.correct ![x] z
 simp [literalRecHistoryFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp [literalPsetApplicationGraph_eval,hg,eq_comm]

/-- No recursion theorem is assumed: this is the literal unique-or-zero description graph. -/
def literalRecursion_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t110 (e 0) A (v 0)) := by
 let g := literalApply_certificate a
 let p : FormulaCertificate e 2 (fun v=>
  ∃s,t84 (t109 s) 0=e 0 ∧ t84 (t109 s) (v 1)=v 0 ∧
  ∀k,k<v 1 → t84 (t109 s) (k+1)=t84 A (t84 (t109 s) k)) := {
  formula := literalRecHistoryFormula g.formula
  correct := by
   intro v
   have hv : ![v 0,v 1]=v := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
   rw [←hv]
   exact (literalRecHistoryFormula_eval g (v 0) (v 1)).symm }
 let out := FunctionGraphCertificate.ofDescription p
 refine ⟨out.formula,?_⟩
 intro v y
 rw [out.correct]
 unfold t110 t40 t15
 classical
 simp [t9,t1,t8,t2,t0,t10,t28,t29,literalLt_order,and_assoc]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1905 (from ProofSources/ModelReplay1905.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1905 recS
theorem p1905 (e : Nat → M) (a0 : M) (a1 : (M → Prop)) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a1 (v 0))) : (t10 (M := M) (t110 (M := M) (a0) (a1) (t29 (M := M) (a2))) (t84 (M := M) (a1) (t110 (M := M) (a0) (a1) (a2)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : M := (t29 (M := M) u0)
  let e2  : M := (t29 (M := M) (a2))
  let e3 (u0 : M) : M := (t110 (M := M) (a0) (a1) u0)
  let e4  : M := (t110 (M := M) (a0) (a1) (a2))
  let e5 (u0 : M) : M := (t110 (M := M) (a0) (a1) (e1 u0))
  let e6  : M := (t110 (M := M) (a0) (a1) (e2))
  let e7 (u0 : M) : M := (t84 (M := M) (a1) (e3 u0))
  let e8  : M := (t84 (M := M) (a1) (e4))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e10 (u0 : M) : M := (t29 (M := M) u0)
  let e11 (u0 : M) : M := (t110 (M := M) (a0) (a1) u0)
  let e12 (u0 : M) : M := (t110 (M := M) (a0) (a1) (e10 u0))
  let e13 (u0 : M) : M := (t84 (M := M) (a1) (e11 u0))
  let e14 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 (e10 u0))
  let e15 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (e10 u0))
  let e16 (u0 : M) : M := (t110 (M := M) (a0) (a1) u0)
  let e17 (u0 : M) (u1 : M) : M := (t50 (M := M) (e15 u0 u1) (e13 u0) (e16 u1))
  let e18 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e14 u0 x0_0)))
  let e19 (u0 : M) : Prop := (t49 (M := M) (e18 u0))
  let e20 (u0 : M) : (M → Prop) := (t109 (M := M) u0)
  let e21 (u0 : M) (u1 : M) : M := (t84 (M := M) (e20 u0) u1)
  let e22 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e21 u1 u2) (e17 u0 u2))
  let e23 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e14 u0 u2) (e22 u0 u1 u2))
  let e24 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e23 u0 u1 x0_0)))
  let e25 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e24 u0 x0_0)))
  let e26  : M := (t28 (M := M))
  let e27 (u0 : M) : Prop := (t10 (M := M) u0 (e26))
  let e28 (u0 : M) : Prop := (t1 (e27 u0))
  let e29 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0 u1) (e28 u1))
  let e30 (u0 : M) (u1 : M) : Prop := (t1 (e15 u0 u1))
  let e31 (u0 : M) (u1 : M) : Prop := (t0 (e27 u1) (e30 u0 u1))
  let e32 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e17 u0 u1) (e16 u1))
  let e33  : M := (t110 (M := M) (a0) (a1) (e26))
  let e34 (u0 : M) : M := (t84 (M := M) (e20 u0) (e26))
  let e35 (u0 : M) : Prop := (t47 (M := M) (e26) (e10 u0))
  let e36 (u0 : M) : Prop := (t10 (M := M) (e34 u0) (e33))
  let e37 (u0 : M) (u1 : M) : Prop := (t0 (e35 u0) (e36 u1))
  let e38 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u0 u1)
  let e39 (u0 : M) : Prop := (t10 (M := M) (e5 u0) (e7 u0))
  let e40 (u0 : M) (u1 : M) : Prop := (t0 (e38 u0 u1) (e39 u0))
  let e41 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e40 x0_0 u0)))
  let e42 (u0 : M) : Prop := (t10 (M := M) (e34 u0) (a0))
  let e43 (u0 : M) (u1 : M) : M := (t84 (M := M) (e20 u1) (e10 u0))
  let e44 (u0 : M) : Prop := (t47 (M := M) (e10 u0) (e10 u0))
  let e45 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e43 u0 u1) (e13 u0))
  let e46 (u0 : M) (u1 : M) : Prop := (t0 (e44 u0) (e45 u0 u1))
  let e47 (u0 : M) (u1 : M) : Prop := (t2 (e41 u0) (e24 u0 u1))
  let e48 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 u0)
  let e49 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e47 u0 u1) (e48 u0 u2))
  let e50 (u0 : M) : M := (t29 (M := M) u0)
  let e51 (u0 : M) (u1 : M) : Prop := (t47 (M := M) (e50 u1) (e10 u0))
  let e52 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e50 u1))
  let e53 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e50 u1) (e10 u0))
  let e54 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e55 (u0 : M) : M := (t110 (M := M) (a0) (a1) (e50 u0))
  let e56 (u0 : M) (u1 : M) : M := (t84 (M := M) (e20 u0) (e50 u1))
  let e57 (u0 : M) (u1 : M) : M := (t50 (M := M) (e54 u0 u1) (e13 u0) (e55 u1))
  let e58 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e56 u1 u2) (e57 u0 u2))
  let e59 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e51 u0 u2) (e58 u0 u1 u2))
  let e60 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e57 u0 u1) (e13 u0))
  let e61 (u0 : M) (u1 : M) : M := (t84 (M := M) (e20 u0) u1)
  let e62 (u0 : M) : M := (t110 (M := M) (a0) (a1) u0)
  let e63 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e64 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 (e10 u0))
  let e65 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e14 u0 u1) (e64 u0 u2))
  let e66 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e48 u0 u2) (e63 u1 u2))
  let e67 (u0 : M) : Prop := (t47 (M := M) u0 (e10 u0))
  let e68 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e23 u0 u1 u2) (e22 u0 u1 u2))
  let e69 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e21 u0 u1) (e61 u0 u2))
  let e70 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 (e10 u0))
  let e71 (u0 : M) (u1 : M) : Prop := (t0 (e70 u0 u1) (e30 u0 u1))
  let e72 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 u0)
  let e73 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e16 u0) (e62 u1))
  let e74 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e61 u0 u1) (e62 u1))
  let e75 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e62 u1) (e61 u0 u1))
  let e76 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e24 u0 u1) (e75 u1 u2))
  let e77 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e62 u1) (e11 u0))
  let e78 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e49 u0 u1 u2) (e54 u0 u2))
  let e79 (u0 : M) (u1 : M) : M := (t84 (M := M) (a1) (e61 u0 u1))
  let e80 (u0 : M) (u1 : M) : Prop := (t1 (e54 u0 u1))
  let e81 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e57 u0 u1) (e55 u1))
  let e82 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e83 (u0 : M) (u1 : M) : Prop := (t4 (e82 u0 u1) (e54 u0 u1))
  let e84 (u0 : M) (u1 : M) : Prop := (t0 (e80 u0 u1) (e82 u0 u1))
  let e85 (u0 : M) (u1 : M) : Prop := (t0 (e83 u0 u1) (e84 u0 u1))
  let e86 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e87 (u0 : M) : M := (t84 (M := M) (a1) (e62 u0))
  let e88 (u0 : M) : Prop := (t10 (M := M) (e55 u0) (e87 u0))
  let e89 (u0 : M) (u1 : M) : Prop := (t0 (e82 u0 u1) (e88 u1))
  let e90 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e49 u0 u1 u2) (e80 u0 u2))
  let e91 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e57 u0 u2) (e79 u1 u2))
  let e92 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e56 u0 u1) (e79 u0 u1))
  let e93 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 (e10 u0))
  let e94 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e93 u0 u2) (e92 u1 u2))
  let e95 (u0 : M) : Prop := (t10 (M := M) (e12 u0) (e13 u0))
  let e96  : Prop := (t6)
  let e97  : Prop := (t10 (M := M) (e6) (e8))
  let ee : Nat → M := fun i => Nat.casesOn i a0 e
  let recGraph : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun v => t110 (M := M) a0 a1 (v 0)) :=
    literalRecursion_certificate (predicate.prependParameter a0)
  let appGraph := literalApply_certificate (predicate.prependParameter a0)
  let stepCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e39 (v 0)) := {
    formula := (recGraph.precomposeSucc.equal (appGraph.compose (G := fun x => t110 (M := M) a0 a1 x) recGraph)).formula
    correct := by
      intro v
      exact (recGraph.precomposeSucc.equal (appGraph.compose (G := fun x => t110 (M := M) a0 a1 x) recGraph)).correct v
  }
  let trueCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun _ => e96) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.numeral 0), (Semiterm.numeral 0)])
    correct := by intro v; simp [e96,t6]
  }
  let ep (n : M) : Nat → M := fun i => Nat.casesOn i (e13 n) (fun i => Nat.casesOn i n ee)
  let domainCertificate (n : M) : ZF209.MM0ModelPeano.FormulaCertificate (ep n) 1 (fun v => e14 n (v 0)) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 1), (Semiterm.numeral 1)])]))
    correct := by
      intro v
      classical
      simp [e14,e10,t47,t9,t1,t8,t10,t44,ep,t29]
  }
  let conditionCertificate (n : M) : ZF209.MM0ModelPeano.FormulaCertificate (ep n) 1 (fun v => e15 n (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 1), (Semiterm.numeral 1)])])
    correct := by intro v; rfl
  }
  let constantGraph (n : M) : ZF209.MM0ModelPeano.FunctionGraphCertificate (ep n) 1 (fun _ => e13 n) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.fvar 0)])
    correct := by intro v y; rfl
  }
  let branchGraph (n : M) : ZF209.MM0ModelPeano.FunctionGraphCertificate (ep n) 1 (fun v => e17 n (v 0)) :=
    literalConditional_certificate (P := fun x => e15 n x) (F := fun _ => e13 n) (G := fun x => t110 (M := M) a0 a1 x)
      (conditionCertificate n) (constantGraph n) ((recGraph.prependParameter n).prependParameter (e13 n))
  have v0 := fun z0 : M => p739 (M := M) z0 (a2)
  have v1 := fun z0 : M => p1901 (M := M) (e0 z0) (a0) (a1) (e1 z0) (e2) (v0 z0)
  have v2 := fun z0 : M => p1902 (M := M) (a0) (a1) z0 (a2)
  have v3 := fun z0 : M => p1479 (M := M) (e0 z0) (a1) (e3 z0) (e4) (v2 z0)
  have v4 := fun z0 : M => p350 (M := M) (e0 z0) (e5 z0) (e6) (e7 z0) (e8) (v1 z0) (v3 z0)
  have v5 := fun z0 : M => fun z1 : M => p739 (M := M) z0 z1
  have v6 := fun z0 : M => fun z1 : M => p1901 (M := M) (e9 z0 z1) (a0) (a1) (e1 z0) (e10 z1) (v5 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p1902 (M := M) (a0) (a1) z0 z1
  have v8 := fun z0 : M => fun z1 : M => p1479 (M := M) (e9 z0 z1) (a1) (e3 z0) (e11 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p350 (M := M) (e9 z0 z1) (e5 z0) (e12 z1) (e7 z0) (e13 z1) (v6 z0 z1) (v8 z0 z1)
  have v10 := fun z0 : M => p1894 (M := M) (ep z0) (fun w1 : M => (e14 z0 w1)) (fun w1 : M => (e17 z0 w1)) (domainCertificate z0) (branchGraph z0)
  have v11 := fun z0 : M => p974 (M := M) (e10 z0)
  have v12 := fun z0 : M => b3 (e19 z0) (e25 z0) (v10 z0) (v11 z0)
  have v13 := p1904 (M := M) (a0) (a1)
  have v14 := fun z0 : M => p868 (M := M) (e10 z0)
  have v15 := fun z0 : M => fun z1 : M => p853 (M := M) z1 (e26) (e10 z0)
  have v16 := fun z0 : M => fun z1 : M => p1480 (M := M) (e20 z0) z1 (e26)
  have v17 := fun z0 : M => fun z1 : M => p987 (M := M) (e15 z0 z1) (e13 z0) (e16 z1)
  have v18 := fun z0 : M => fun z1 : M => p38 (e15 z0 z1) (e27 z1)
  have v19 := fun z0 : M => fun z1 : M => p743 (M := M) z1 z0
  have v20 : (∀ z0 : M, (∀ z1 : M, (e29 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e29 z0 z1))) from v19)
  have v21 := fun z0 : M => fun z1 : M => b3 (e29 z0 z1) (e31 z0 z1) (v18 z0 z1) (v20 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => p10 (e27 z1) (e30 z0 z1) (e32 z0 z1) (v17 z0 z1) (v21 z0 z1)
  have v23 := fun z0 : M => p1902 (M := M) (a0) (a1) z0 (e26)
  have v24 := fun z0 : M => fun z1 : M => p357 (M := M) (e27 z1) (e17 z0 z1) (e16 z1) (e33) (v22 z0 z1) (v23 z1)
  have v25 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (e27 z2) (e21 z1 z2) (e34 z1) (e17 z0 z2) (e33) (v16 z1 z2) (v24 z0 z2)
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e27 z2) (e14 z0 z2) (e35 z0) (e22 z0 z1 z2) (e36 z1) (v15 z0 z2) (v25 z0 z1 z2)
  have v27 := fun z0 : M => fun z1 : M => p440 (M := M) (e26) (fun w0 : M => (e23 z0 z1 w0)) (e37 z0 z1) ((fun w0 : M => v26 z0 z1 w0))
  have v28 := fun z0 : M => fun z1 : M => p7 (e24 z0 z1) (e35 z0) (e36 z1) (v14 z0) (v27 z0 z1)
  have v29 := fun z0 : M => fun z1 : M => p362 (M := M) (e24 z0 z1) (e34 z1) (e33) (a0) (v13) (v28 z0 z1)
  have v30 := fun z0 : M => fun z1 : M => p63 (e41 z0) (e24 z0 z1) (e42 z1) (v29 z0 z1)
  have v31 := fun z0 : M => p857 (M := M) (e10 z0)
  have v32 := fun z0 : M => fun z1 : M => p853 (M := M) z1 (e10 z0) (e10 z0)
  have v33 := fun z0 : M => fun z1 : M => fun z2 : M => p1480 (M := M) (e20 z1) z2 (e10 z0)
  have v34 := fun z0 : M => fun z1 : M => p986 (M := M) (e15 z0 z1) (e13 z0) (e16 z1)
  have v35 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (e15 z0 z2) (e21 z1 z2) (e43 z0 z1) (e17 z0 z2) (e13 z0) (v33 z0 z1 z2) (v34 z0 z2)
  have v36 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e15 z0 z2) (e14 z0 z2) (e44 z0) (e22 z0 z1 z2) (e45 z0 z1) (v32 z0 z2) (v35 z0 z1 z2)
  have v37 := fun z0 : M => fun z1 : M => p440 (M := M) (e10 z0) (fun w0 : M => (e23 z0 z1 w0)) (e46 z0 z1) ((fun w0 : M => v36 z0 z1 w0))
  have v38 := fun z0 : M => fun z1 : M => p7 (e24 z0 z1) (e44 z0) (e45 z0 z1) (v31 z0) (v37 z0 z1)
  have v39 := fun z0 : M => fun z1 : M => p63 (e41 z0) (e24 z0 z1) (e45 z0 z1) (v38 z0 z1)
  have v40 := fun z0 : M => fun z1 : M => p910 (M := M) z1 z0
  have v41 := fun z0 : M => fun z1 : M => p871 (M := M) z1 z0
  have v42 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e47 z0 z1) (e48 z0 z2)
  have v43 := fun z0 : M => fun z1 : M => fun z2 : M => p153 (e49 z0 z1 z2) (e48 z0 z2) (e51 z0 z2) (v41 z0 z2) (v42 z0 z1 z2)
  have v44 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e41 z0) (e24 z0 z1) (e48 z0 z2)
  have v45 := fun z0 : M => fun z1 : M => fun z2 : M => p853 (M := M) z1 (e50 z2) (e10 z0)
  have v46 := fun z0 : M => fun z1 : M => fun z2 : M => p1480 (M := M) (e20 z0) z1 (e50 z2)
  have v47 := fun z0 : M => fun z1 : M => b735 (M := M) z1 z0
  have v48 := fun z0 : M => fun z1 : M => fun z2 : M => p346 (M := M) z1 (e50 z2) (e10 z0)
  have v49 := fun z0 : M => fun z1 : M => fun z2 : M => p159 (e52 z1 z2) (e15 z0 z1) (e53 z0 z2) (e54 z0 z2) (v47 z0 z2) (v48 z0 z1 z2)
  have v50 := fun z0 : M => fun z1 : M => fun z2 : M => p354 (M := M) (e52 z1 z2) (e13 z0)
  have v51 := fun z0 : M => fun z1 : M => p1902 (M := M) (a0) (a1) z0 (e50 z1)
  have v52 := fun z0 : M => fun z1 : M => fun z2 : M => p978 (M := M) (e52 z1 z2) (e15 z0 z1) (e54 z0 z2) (e13 z0) (e13 z0) (e16 z1) (e55 z2) (v49 z0 z1 z2) (v50 z0 z1 z2) (v51 z1 z2)
  have v53 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p350 (M := M) (e52 z2 z3) (e21 z1 z2) (e56 z1 z3) (e17 z0 z2) (e57 z0 z3) (v46 z1 z2 z3) (v52 z0 z2 z3)
  have v54 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p188 (e52 z2 z3) (e14 z0 z2) (e51 z0 z3) (e22 z0 z1 z2) (e58 z0 z1 z3) (v45 z0 z2 z3) (v53 z0 z1 z2 z3)
  have v55 := fun z0 : M => fun z1 : M => fun z2 : M => p440 (M := M) (e50 z2) (fun w0 : M => (e23 z0 z1 w0)) (e59 z0 z1 z2) ((fun w0 : M => v54 z0 z1 w0 z2))
  have v56 := fun z0 : M => fun z1 : M => fun z2 : M => p11 (e49 z0 z1 z2) (e24 z0 z1) (e59 z0 z1 z2) (v44 z0 z1 z2) (v55 z0 z1 z2)
  have v57 := fun z0 : M => fun z1 : M => fun z2 : M => p6 (e49 z0 z1 z2) (e51 z0 z2) (e58 z0 z1 z2) (v43 z0 z1 z2) (v56 z0 z1 z2)
  have v58 := fun z0 : M => fun z1 : M => p986 (M := M) (e54 z0 z1) (e13 z0) (e55 z1)
  have v59 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e49 z0 z1 z2) (e54 z0 z2) (e60 z0 z2) (v58 z0 z2)
  have v60 := fun z0 : M => fun z1 : M => p341 (M := M) (e61 z0 z1) (e62 z1)
  have v61 := fun z0 : M => fun z1 : M => fun z2 : M => p287 (e14 z0 z2) (e22 z0 z1 z2)
  have v62 := fun z0 : M => fun z1 : M => fun z2 : M => p853 (M := M) z1 z2 (e10 z0)
  have v63 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e48 z0 z2) (e63 z1 z2) (e65 z0 z1 z2) (v62 z0 z1 z2)
  have v64 := fun z0 : M => fun z1 : M => fun z2 : M => p53 (e48 z0 z2) (e63 z1 z2)
  have v65 := fun z0 : M => p867 (M := M) z0
  have v66 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e66 z0 z1 z2) (e67 z0) (v65 z0)
  have v67 := fun z0 : M => fun z1 : M => fun z2 : M => p872 (M := M) (e66 z0 z1 z2) z2 z0 (e10 z0) (v64 z0 z1 z2) (v66 z0 z1 z2)
  have v68 := fun z0 : M => fun z1 : M => fun z2 : M => p120 (e66 z0 z1 z2) (e64 z0 z2) (e14 z0 z1) (v63 z0 z1 z2) (v67 z0 z1 z2)
  have v69 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p10 (e66 z0 z2 z3) (e14 z0 z2) (e68 z0 z1 z2) (v61 z0 z1 z2) (v68 z0 z2 z3)
  have v70 := fun z0 : M => fun z1 : M => fun z2 : M => p1480 (M := M) (e20 z0) z1 z2
  have v71 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p63 (e48 z0 z3) (e63 z2 z3) (e69 z1 z2 z3) (v70 z1 z2 z3)
  have v72 := fun z0 : M => fun z1 : M => p914 (M := M) z1 (e10 z0)
  have v73 : (∀ z0 : M, (∀ z1 : M, (e71 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e71 z0 z1))) from v72)
  have v74 := fun z0 : M => fun z1 : M => p910 (M := M) z1 z0
  have v75 := fun z0 : M => fun z1 : M => fun z2 : M => p853 (M := M) z1 z2 z0
  have v76 := fun z0 : M => fun z1 : M => p8 (e48 z0 z1)
  have v77 := fun z0 : M => fun z1 : M => fun z2 : M => p165 (e48 z0 z2) (e72 z0 z1) (e63 z1 z2) (e48 z0 z2) (v75 z0 z1 z2) (v76 z0 z2)
  have v78 := fun z0 : M => fun z1 : M => fun z2 : M => p83 (e48 z0 z2) (e63 z1 z2) (e72 z0 z1) (v77 z0 z1 z2)
  have v79 := fun z0 : M => fun z1 : M => fun z2 : M => p153 (e66 z0 z1 z2) (e72 z0 z1) (e70 z0 z1) (v74 z0 z1) (v78 z0 z1 z2)
  have v80 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e66 z0 z1 z2) (e70 z0 z1) (e30 z0 z1) (v73 z0 z1) (v79 z0 z1 z2)
  have v81 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e66 z0 z1 z2) (e30 z0 z1) (e32 z0 z1) (v17 z0 z1) (v80 z0 z1 z2)
  have v82 := fun z0 : M => fun z1 : M => p1902 (M := M) (a0) (a1) z0 z1
  have v83 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e48 z0 z2) (e63 z1 z2) (e73 z1 z2) (v82 z1 z2)
  have v84 := fun z0 : M => fun z1 : M => fun z2 : M => p357 (M := M) (e66 z0 z1 z2) (e17 z0 z1) (e16 z1) (e62 z2) (v81 z0 z1 z2) (v83 z0 z1 z2)
  have v85 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p350 (M := M) (e66 z0 z2 z3) (e21 z1 z2) (e61 z1 z3) (e17 z0 z2) (e62 z3) (v71 z0 z1 z2 z3) (v84 z0 z2 z3)
  have v86 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p145 (e66 z0 z2 z3) (e23 z0 z1 z2) (e22 z0 z1 z2) (e74 z1 z3) (v69 z0 z1 z2 z3) (v85 z0 z1 z2 z3)
  have v87 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p106 (e66 z0 z2 z3) (e23 z0 z1 z2) (e74 z1 z3) (v86 z0 z1 z2 z3)
  have v88 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p18 (e66 z0 z2 z3) (e23 z0 z1 z2) (e74 z1 z3) (e75 z1 z3) (v60 z1 z3) (v87 z0 z1 z2 z3)
  have v89 := fun z0 : M => fun z1 : M => fun z2 : M => p448 (M := M) (e75 z1 z2) (e48 z0 z2) z2 (fun w1 : M => (e23 z0 z1 w1)) ((fun w1 : M => v88 z0 z1 w1 z2))
  have v90 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e47 z0 z1) (e48 z0 z2) (e76 z0 z1 z2) (v89 z0 z1 z2)
  have v91 := fun z0 : M => fun z1 : M => fun z2 : M => p6 (e49 z0 z1 z2) (e24 z0 z1) (e75 z1 z2) (v44 z0 z1 z2) (v90 z0 z1 z2)
  have v92 := fun z0 : M => fun z1 : M => fun z2 : M => p62 (e49 z0 z1 z2) (e54 z0 z2) (e75 z1 z2) (v91 z0 z1 z2)
  have v93 := fun z0 : M => fun z1 : M => p1902 (M := M) (a0) (a1) z1 z0
  have v94 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e49 z0 z1 z2) (e54 z0 z2) (e77 z0 z2) (v93 z0 z2)
  have v95 := fun z0 : M => fun z1 : M => fun z2 : M => p353 (M := M) (e78 z0 z1 z2) (e61 z1 z2) (e62 z2) (e11 z0) (v92 z0 z1 z2) (v94 z0 z1 z2)
  have v96 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e78 z0 z1 z2) (a1) (e61 z1 z2) (e11 z0) (v95 z0 z1 z2)
  have v97 := fun z0 : M => fun z1 : M => fun z2 : M => p359 (M := M) (e78 z0 z1 z2) (e57 z0 z2) (e13 z0) (e79 z1 z2) (v59 z0 z1 z2) (v96 z0 z1 z2)
  have v98 := fun z0 : M => fun z1 : M => p987 (M := M) (e54 z0 z1) (e13 z0) (e55 z1)
  have v99 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e49 z0 z1 z2) (e80 z0 z2) (e81 z0 z2) (v98 z0 z2)
  have v100 := fun z0 : M => fun z1 : M => p266 (e82 z0 z1) (e54 z0 z1)
  have v101 : (∀ z0 : M, (∀ z1 : M, (e85 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e85 z0 z1))) from v100)
  have v102 := fun z0 : M => fun z1 : M => p926 (M := M) z1 z0
  have v103 := fun z0 : M => fun z1 : M => fun z2 : M => p153 (e49 z0 z1 z2) (e48 z0 z2) (e83 z0 z2) (v102 z0 z2) (v42 z0 z1 z2)
  have v104 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e49 z0 z1 z2) (e83 z0 z2) (e84 z0 z2) (v101 z0 z2) (v103 z0 z1 z2)
  have v105 := fun z0 : M => fun z1 : M => fun z2 : M => p83 (e49 z0 z1 z2) (e80 z0 z2) (e82 z0 z2) (v104 z0 z1 z2)
  have v106 := fun z0 : M => fun z1 : M => fun z2 : M => p75 (e41 z0) (e24 z0 z1) (e48 z0 z2) (e80 z0 z2)
  have v107 := fun z0 : M => fun z1 : M => fun z2 : M => p889 (M := M) z0 z2 z1
  have v108 := fun z0 : M => fun z1 : M => p739 (M := M) z0 z1
  have v109 := fun z0 : M => fun z1 : M => p1901 (M := M) (e86 z0 z1) (a0) (a1) (e1 z0) (e50 z1) (v108 z0 z1)
  have v110 := fun z0 : M => fun z1 : M => p1902 (M := M) (a0) (a1) z0 z1
  have v111 := fun z0 : M => fun z1 : M => p1479 (M := M) (e86 z0 z1) (a1) (e3 z0) (e62 z1) (v110 z0 z1)
  have v112 := fun z0 : M => fun z1 : M => p350 (M := M) (e86 z0 z1) (e5 z0) (e55 z1) (e7 z0) (e87 z1) (v109 z0 z1) (v111 z0 z1)
  have v113 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e86 z0 z2) (e38 z0 z1) (e82 z1 z2) (e39 z0) (e88 z2) (v107 z0 z1 z2) (v112 z0 z2)
  have v114 := fun z0 : M => fun z1 : M => p440 (M := M) z1 (fun w0 : M => (e40 w0 z0)) (e89 z0 z1) ((fun w0 : M => v113 w0 z0 z1))
  have v115 := fun z0 : M => fun z1 : M => fun z2 : M => p11 (e90 z0 z1 z2) (e41 z0) (e89 z0 z2) (v106 z0 z1 z2) (v114 z0 z2)
  have v116 := fun z0 : M => fun z1 : M => fun z2 : M => p6 (e90 z0 z1 z2) (e82 z0 z2) (e88 z2) (v105 z0 z1 z2) (v115 z0 z1 z2)
  have v117 := fun z0 : M => fun z1 : M => fun z2 : M => p62 (e49 z0 z1 z2) (e80 z0 z2) (e75 z1 z2) (v91 z0 z1 z2)
  have v118 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e90 z0 z1 z2) (a1) (e62 z2) (e61 z1 z2) (v117 z0 z1 z2)
  have v119 := fun z0 : M => fun z1 : M => fun z2 : M => p357 (M := M) (e90 z0 z1 z2) (e55 z2) (e87 z2) (e79 z1 z2) (v116 z0 z1 z2) (v118 z0 z1 z2)
  have v120 := fun z0 : M => fun z1 : M => fun z2 : M => p357 (M := M) (e90 z0 z1 z2) (e57 z0 z2) (e55 z2) (e79 z1 z2) (v99 z0 z1 z2) (v119 z0 z1 z2)
  have v121 := fun z0 : M => fun z1 : M => fun z2 : M => p99 (e49 z0 z1 z2) (e54 z0 z2) (e91 z0 z1 z2) (v97 z0 z1 z2) (v120 z0 z1 z2)
  have v122 := fun z0 : M => fun z1 : M => fun z2 : M => p357 (M := M) (e49 z0 z1 z2) (e56 z1 z2) (e57 z0 z2) (e79 z1 z2) (v57 z0 z1 z2) (v121 z0 z1 z2)
  have v123 := fun z0 : M => fun z1 : M => fun z2 : M => p84 (e47 z0 z1) (e48 z0 z2) (e92 z1 z2) (v122 z0 z1 z2)
  have v124 := fun z0 : M => fun z1 : M => fun z2 : M => p162 (e47 z0 z1) (e93 z0 z2) (e48 z0 z2) (e92 z1 z2) (v40 z0 z2) (v123 z0 z1 z2)
  have v125 := fun z0 : M => fun z1 : M => p338 (M := M) (e47 z0 z1) (fun w0 : M => (e94 z0 z1 w0)) ((fun w0 : M => v124 z0 z1 w0))
  have v126 := fun z0 : M => fun z1 : M => p1903 (M := M) (e47 z0 z1) (a1) z1 (e10 z0) (e13 z0) (a0) (v30 z0 z1) (v39 z0 z1) (v125 z0 z1)
  have v127 := fun z0 : M => p425 (M := M) (e41 z0) (fun w0 : M => (e24 z0 w0)) (e95 z0) ((fun w0 : M => v126 z0 w0))
  have v128 := fun z0 : M => p7 (e41 z0) (e25 z0) (e95 z0) (v12 z0) (v127 z0)
  have v129 := fun z0 : M => p63 (e96) (e41 z0) (e95 z0) (v128 z0)
  have v130 := p968 (M := M) ee (e96) (fun w2 : M => (a2)) (fun w1 : M => (e39 w1)) (fun w2 : M => (e97)) (fun w2 : M => (e95 w2)) trueCertificate stepCertificate ((fun w1 : M => (fun w2 : M => v4 w1))) ((fun w1 : M => (fun w2 : M => v9 w1 w2))) ((fun w2 : M => v129 w2)) 0
  have v131 := p318 (e97) (v130)
  exact v131

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1914 (from ProofSources/ModelReplay1914.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1906 recnauxeqd
theorem p1906 (a0 : Prop) (a1 : M) (a2 : M) (a3 : (M → Prop)) (a4 : (M → Prop)) (a5 : M) (a6 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t17 (M := M) (a3) (a4)))) (h2 : (t0 (a0) (t10 (M := M) (a5) (a6)))) : (t0 (a0) (t10 (M := M) (t111 (M := M) (a1) (a3) (a5)) (t111 (M := M) (a2) (a4) (a6)))) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) : M := (t64 (M := M) u0)
  let e2 (u0 : M) : M := (t29 (M := M) (e1 u0))
  let e3 (u0 : M) : M := (t84 (M := M) (a3) u0)
  let e4 (u0 : M) : M := (t84 (M := M) (a4) u0)
  let e5 (u0 : M) : M := (t63 (M := M) (e2 u0) (e3 u0))
  let e6 (u0 : M) : M := (t63 (M := M) (e2 u0) (e4 u0))
  let e14  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t111 (M := M) (a1) (a3) (a5)))) ((show M from (t111 (M := M) (a2) (a4) (a6))))))))
  have v0 := p1247 (M := M) (a0) (e0) (a1) (a2) (h0)
  have v1 := fun z0 : M => p1477 (M := M) (a0) (a3) (a4) z0 (h1)
  have v2 := fun z0 : M => p1247 (M := M) (a0) (e2 z0) (e3 z0) (e4 z0) (v1 z0)
  have v3 := p1436 (M := M) (a0) (fun w1 : M => (e5 w1)) (fun w1 : M => (e6 w1)) ((fun w1 : M => v2 w1))
  have v4 := p1895 (M := M) (a0) ((show M from (t63 (M := M) (e0) (a1)))) ((show M from (t63 (M := M) (e0) (a2)))) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e5 x0_0))))) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e6 x0_0))))) (a5) (a6) (v0) (v3) (h2)
  have v5 : (e14) := (show (e14) from v4)
  exact v5
-- Actual MMB 1907 recnauxeq
theorem p1912 (a0 : Prop) (a1 : M) (a2 : (M → Prop)) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t111 (M := M) (a1) (a2) (a3)) (t111 (M := M) (a1) (a2) (a4)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p562 (M := M) (a0) (a2)
  have v2 := p1906 (M := M) (a0) (a1) (a1) (a2) (a2) (a3) (a4) (v0) (v1) (h0)
  exact v2
-- Actual MMB 1913 recnauxeq3
theorem p1914 (a0 : (M → Prop)) (a1 : M)  : (t10 (M := M) (t111 (M := M) (a1) (a0) (t28 (M := M))) (t63 (M := M) (t28 (M := M)) (a1))) := by
  let e0  : M := (t28 (M := M))
  let e1  : M := (t63 (M := M) (e0) (a1))
  let e2 (u0 : M) : M := (t64 (M := M) u0)
  let e3 (u0 : M) : M := (t29 (M := M) (e2 u0))
  let e4 (u0 : M) : M := (t84 (M := M) (a0) u0)
  let e5 (u0 : M) : M := (t63 (M := M) (e3 u0) (e4 u0))
  let e8  : Prop := (t10 (M := M) ((show M from (t111 (M := M) (a1) (a0) (e0)))) (e1))
  have v0 := p1904 (M := M) (e1) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e5 x0_0)))))
  have v1 : (e8) := (show (e8) from v0)
  exact v1

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralFunctionGraphCertificate (from ProofSources/ModelLiteralFunctionGraphCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalFst_certificate (e : Nat → M) :
 FunctionGraphCertificate e 1 (fun v => t64 (v 0)) where
 formula := Rew.bind (L:=ℒₒᵣ) Semiterm.bvar Empty.elim ▹ unpairLeftGraph.val
 correct := by
   intro v y
   rw [Semiformula.eval_rew,literalFst_modelUnpairLeft]
   have he : (fun x : Empty => Semiterm.val (L:=ℒₒᵣ) (y :> v) e x.elim) = Empty.elim := by funext x; exact x.elim
   change unpairLeftGraph.val.Eval (y :> v) (fun x : Empty => Semiterm.val (L:=ℒₒᵣ) (y :> v) e x.elim) ↔ _
   rw [he]
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
   simpa [Function.comp_def,hv,modelUnpairLeft] using
     graphValue_spec unpairLeftGraph unpairLeftGraph_total y ![v 0]

def literalGraph_certificate {e : Nat → M} {F : M → M}
 (g : FunctionGraphCertificate e 1 (fun v => F (v 0))) :
 FormulaCertificate e 1 (fun v => t82 F (v 0)) where
 formula := ∃¹ (Rew.bind (L:=ℒₒᵣ) ![#1,#0] Semiterm.fvar ▹ (g.pairWithArgument).formula)
 correct := by
   intro v
   classical
   have h (x : M) := (g.pairWithArgument).correct ![x] (v 0)
   simp [Semiformula.eval_rew,Function.comp_def]
   have hm (x : M) : (fun i => Semiterm.val (L:=ℒₒᵣ) (x :> v) e (![#1,#0] i : ArithmeticSemiterm Nat 2)) = ![v 0,x] := by
     funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
   simp only [hm,h]
   simp [t82,t15,t9,t1,t8,t10]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralPairCompositionCertificate (from ProofSources/ModelLiteralPairCompositionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalPairFunctionsFormula (f g : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 ∃¹ ∃¹ (((Rew.bind (L:=ℒₒᵣ) ![#1,#3] Semiterm.fvar ▹ f) ⋏
          (Rew.bind (L:=ℒₒᵣ) ![#0,#3] Semiterm.fvar ▹ g)) ⋏
         (Rew.bind (L:=ℒₒᵣ) ![#2,#1,#0] Semiterm.fvar ▹ literalPairGraph))
lemma literalPairFunctionsFormula_eval (f g : ArithmeticSemiformula Nat 2)
 (e : Nat → M) (z x : M) :
 (literalPairFunctionsFormula f g).Eval ![z,x] e ↔
 ∃u v,f.Eval ![u,x] e ∧ g.Eval ![v,x] e ∧ z=t63 u v := by
 simp [literalPairFunctionsFormula,Semiformula.eval_rew,Function.comp_def]
 have h1 (w : Fin 4 → M) : (fun i => Semiterm.val w e (![#1,#3] i : ArithmeticSemiterm Nat 4)) = ![w 1,w 3] := by
   funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
 have h2 (w : Fin 4 → M) : (fun i => Semiterm.val w e (![#0,#3] i : ArithmeticSemiterm Nat 4)) = ![w 0,w 3] := by
   funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
 have h3 (w : Fin 4 → M) : (fun i => Semiterm.val w e (![#2,#1,#0] i : ArithmeticSemiterm Nat 4)) = ![w 2,w 1,w 0] := by
   funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
 simp only [h1,h2,h3,literalPairGraph_eval]
 simp [and_assoc]

def literalPairFunctions_certificate {e : Nat → M} {F G : M → M}
 (f : FunctionGraphCertificate e 1 (fun v => F (v 0)))
 (g : FunctionGraphCertificate e 1 (fun v => G (v 0))) :
 FunctionGraphCertificate e 1 (fun v => t63 (F (v 0)) (G (v 0))) where
 formula := literalPairFunctionsFormula f.formula g.formula
 correct := by
   intro w z
   have hw : ![w 0]=w := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
   rw [←hw,literalPairFunctionsFormula_eval]
   have hf (y : M) := f.correct ![w 0] y
   have hg (y : M) := g.correct ![w 0] y
   simp only [hf,hg]
   constructor
   · rintro ⟨u,v,rfl,rfl,h⟩; exact h
   · intro h; exact ⟨_,_,rfl,rfl,h⟩
end ZF209.MM0ModelReplay
end


