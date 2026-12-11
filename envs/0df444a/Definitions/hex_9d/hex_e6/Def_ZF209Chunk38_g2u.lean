-- Prove2me | Definitions.hex_9d.hex_e6.Def_ZF209Chunk38_g2u
-- name    : ZF209Chunk38_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:21:15.425466+00:00
-- url     : https://prove2.me/theorems/9de65b0d-d17c-5930-aee0-f11521bee0b1
-- title:
--   ZF209Chunk38_g2u
-- statement:
--   ZF209Chunk38_g2u is a chunk in the ZF209 exact-theory development, the 38 successor importing only the published Def_ZF209Chunk37_g2u module. It develops the exact theory context and proof formulas and model replay literals required for the 209-stage construction.

module

public import Definitions.hex_b8.hex_00.Def_ZF209Chunk37_g2u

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
/-! unit: ExactTheoryContextFormula (from ProofSources/ExactTheoryContextFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
def theoryContextFormula (ax : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
 (Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberCodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (ax ⇜ ((Semiterm.bvar 1) :> (![])))))))
def modelTheoryContext (A : M → Prop) (g : M) := ∀ a<g, modelMemberCode a g=0 ∨ A a
lemma theoryContextFormula_defined (ax : 𝚺ᴬ₁.Semisentence 1) (A : M → Prop)
 (hA : 𝚺ᴬ₁.DefinedPred A ax) :
 𝚺ᴬ₁.DefinedPred (modelTheoryContext A) (theoryContextFormula ax) := .mk (by
 intro v
 simp [theoryContextFormula,modelTheoryContext,Semiformula.eval_rew,Function.comp_def,
 Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,memberCodeGraph_defined.iff,hA.iff])
lemma modelTheoryContext_nat (A : Nat → Prop) (g : Nat) :
 modelTheoryContext A g ↔ ∀a,sourceMember a g → A a := by
 constructor
 · intro h a ha
   have hm := (modelMember_nat a g).mpr ha
   have hx := h a (modelMember_lt_nat a g hm)
   rcases hx with hz|ha
   · unfold modelMember at hm; omega
   · exact ha
 · intro h a _
   rcases modelMemberCode_boolean a g with hz|hz
   · exact Or.inl hz
   · exact Or.inr (h a ((modelMember_nat a g).mp hz))
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactTheoryProofFormula (from ProofSources/ExactTheoryProofFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
/-- A genuine arithmetic theory-proof formula, parameterized by actual axiom formalism. -/
def theoryProofFormula (ax : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
 (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((theoryContextFormula ax) ⇜ ((Semiterm.bvar 2) :> (![]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sequentGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (fullTraceFormula ⇜ ((Semiterm.bvar 1) :> (![]))) (memberFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))))))
def modelTheoryProof (A : M → Prop) (f : M) :=
 ∃g p,modelTheoryContext A g ∧ modelTrace modelFullRules p ∧ modelMember (modelSequent g f) p
lemma theoryProofFormula_defined (ax : 𝚺ᴬ₁.Semisentence 1) (A : M → Prop)
 (hA : 𝚺ᴬ₁.DefinedPred A ax) :
 𝚺ᴬ₁.DefinedPred (modelTheoryProof A) (theoryProofFormula ax) := .mk (by
 intro v
 simp [theoryProofFormula,modelTheoryProof,Semiformula.eval_rew,Function.comp_def,
 Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,(theoryContextFormula_defined ax A hA).iff,
 sequentGraph_defined.iff,fullTraceFormula_defined.iff,memberFormula_defined.iff])
lemma theoryProofFormula_nat (ax : 𝚺ᴬ₁.Semisentence 1) (A : Nat → Prop)
 (hA : 𝚺ᴬ₁.DefinedPred A ax) (f : Nat) :
 (theoryProofFormula ax).val.Evalb ![f] ↔ sourceTheoryProvable A f := by
 have he : (theoryProofFormula ax).val.Evalb ![f] ↔ modelTheoryProof A f :=
  (theoryProofFormula_defined ax A hA).iff
 rw [he]
 have hr : (modelFullRules (M:=Nat))=sourceFullRules := by
  funext r xs; exact propext (modelFullRules_nat r xs)
 simp only [modelTheoryProof,modelTheoryContext_nat,modelTrace_nat,hr,modelMember_nat,
 modelSequent_nat,sourceTheoryProvable,sourceFullDerives,numericTraceDerives]
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ModelReplay4287 (from ProofSources/ModelReplay4287.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t299 (a0 : M) (a1 : M)  : M := (t45 (M := M) (t33 (M := M)) (t63 (M := M) (a0) (a1)))
noncomputable def t300 (a0 : M) (a1 : M)  : M := (t44 (M := M) (t45 (M := M) (t33 (M := M)) (t63 (M := M) (a0) (a1))) (t30 (M := M)))
noncomputable def t302 (a0 : M) (a1 : M)  : M := (t44 (M := M) (t45 (M := M) (t33 (M := M)) (t63 (M := M) (a0) (a1))) (t32 (M := M)))
noncomputable def t303   : M := (t30 (M := M))
noncomputable def t322 (a0 : M) (a1 : M)  : M := (t44 (M := M) (t45 (M := M) (t33 (M := M)) (t63 (M := M) (a1) (a0))) (t31 (M := M)))
noncomputable def t323 (a0 : M) (a1 : M) (a2 : M)  : M := (t299 (M := M) (t322 (M := M) (a1) (a0)) (t299 (M := M) (t322 (M := M) (a1) (t299 (M := M) (a0) (a2))) (t322 (M := M) (a1) (a2))))
noncomputable def t324 (a0 : M) (a1 : M) (a2 : M)  : M := (t299 (M := M) (t322 (M := M) (a1) (t299 (M := M) (t302 (M := M) (a2) (a1)) (t30 (M := M)))) (t30 (M := M)))
noncomputable def t325 (a0 : M) (a1 : M) (a2 : M)  : M := (t299 (M := M) (t302 (M := M) (a2) (a1)) (t299 (M := M) (t300 (M := M) (a0) (a2)) (t300 (M := M) (a0) (a1))))
noncomputable def t326 (a0 : M) (a1 : M) (a2 : M)  : M := (t299 (M := M) (t300 (M := M) (a2) (a1)) (t299 (M := M) (t302 (M := M) (a2) (a0)) (t300 (M := M) (a0) (a1))))
noncomputable def t327 (a0 : M) (a1 : M) (a2 : M)  : M := (t299 (M := M) (t322 (M := M) (a1) (t322 (M := M) (a0) (a2))) (t322 (M := M) (a0) (t322 (M := M) (a1) (a2))))
noncomputable def t328 (a0 : M) (a1 : M) (a2 : M)  : M := (t299 (M := M) (t299 (M := M) (t322 (M := M) (a1) (t299 (M := M) (t322 (M := M) (a1) (a2)) (t30 (M := M)))) (t30 (M := M))) (a2))
noncomputable def t329 (a0 : M) (a1 : M) (a2 : M) (a3 : M)  : M := (t299 (M := M) (t299 (M := M) (t299 (M := M) (a2) (a3)) (a1)) (t299 (M := M) (t299 (M := M) (a1) (a2)) (t299 (M := M) (a0) (a2))))
noncomputable def t330 (a0 : M) (a1 : M) (a2 : M)  : M := (t299 (M := M) (t299 (M := M) (t299 (M := M) (t302 (M := M) (a2) (a1)) (t322 (M := M) (a0) (t302 (M := M) (a2) (a1)))) (t299 (M := M) (t299 (M := M) (t300 (M := M) (a2) (a1)) (t322 (M := M) (a0) (t300 (M := M) (a2) (a1)))) (t322 (M := M) (a0) (t299 (M := M) (t322 (M := M) (a2) (t299 (M := M) (t300 (M := M) (a2) (a0)) (t299 (M := M) (t322 (M := M) (a1) (t299 (M := M) (a0) (t299 (M := M) (t322 (M := M) (a1) (t299 (M := M) (t322 (M := M) (a0) (t299 (M := M) (t300 (M := M) (a0) (a1)) (t300 (M := M) (a0) (a2)))) (t322 (M := M) (a2) (t299 (M := M) (a0) (t299 (M := M) (t322 (M := M) (a2) (t299 (M := M) (a0) (t299 (M := M) (t300 (M := M) (a2) (a0)) (t30 (M := M))))) (t30 (M := M))))))) (t30 (M := M))))) (t30 (M := M))))) (t299 (M := M) (t299 (M := M) (a0) (t300 (M := M) (a2) (a0))) (t30 (M := M))))))) (t30 (M := M)))
noncomputable def t331 (a0 : M) (a1 : M) (a2 : M) (a3 : M) (a4 : M)  : Prop := (t4 (t4 (t4 (t4 (t4 (t4 (t4 (t4 (t10 (M := M) (a0) (t28 (M := M))) (t10 (M := M) (a0) (t323 (M := M) (a1) (a2) (a3)))) (t10 (M := M) (a0) (t324 (M := M) (a1) (a2) (a3)))) (t10 (M := M) (a0) (t325 (M := M) (a1) (a2) (a3)))) (t10 (M := M) (a0) (t326 (M := M) (a1) (a2) (a3)))) (t10 (M := M) (a0) (t327 (M := M) (a1) (a2) (a3)))) (t10 (M := M) (a0) (t328 (M := M) (a1) (a2) (a3)))) (t2 (t47 (M := M) (a4) (a2)) (t10 (M := M) (a0) (t329 (M := M) (a1) (a2) (a3) (a4))))) (t2 (t2 (t13 (M := M) (a1) (a2)) (t13 (M := M) (a1) (a3))) (t10 (M := M) (a0) (t330 (M := M) (a1) (a2) (a3)))))
noncomputable def t332   : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t9 (M := M) (fun x3_0 : M => (t9 (M := M) (fun x4_0 : M => (t331 (M := M) x0_0 x1_0 x2_0 x3_0 x4_0)))))))))))
noncomputable def t333   : (M → Prop) := (t73 (M := M) (fun x0_0 : M => (t15 (M := M) (fun x1_0 : M => (t4 (t16 (M := M) x0_0 (t332 (M := M))) (t9 (M := M) (fun x3_0 : M => (t2 (t144 (M := M) x3_0 x1_0) (t144 (M := M) (t299 (M := M) x3_0 x0_0) x1_0)))))))))
noncomputable def t334   : (M → Prop) := (t73 (M := M) (fun x0_0 : M => (t15 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t9 (M := M) (fun x3_0 : M => (t2 (t144 (M := M) x3_0 x1_0) (t10 (M := M) x0_0 (t322 (M := M) x2_0 x3_0)))))))))))
noncomputable def t335   : (M → Prop) := (t20 (M := M) (t333 (M := M)) (t334 (M := M)))
noncomputable def t336 (a0 : M) (a1 : M)  : Prop := (t173 (M := M) (t335 (M := M)) (a0) (a1))
-- Actual MMB 4123 kImpeqd
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay4313 (from ProofSources/ModelReplay4313.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t337 (a0 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t336 (M := M) x0_0 (a0))))
-- Actual MMB 4300 c209Provableeqd
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph299 (from ProofSources/ModelLiteralC209Graph299.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor299_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t299 (v 0) (v 1)) := by
 refine ⟨(∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)])]))),?_⟩
 intro v y
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t299,t44,t45,t33,t32,t31,t30,t29,t28,t303] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph300 (from ProofSources/ModelLiteralC209Graph300.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor300_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t300 (v 0) (v 1)) := by
 refine ⟨(∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)]), (Semiterm.numeral 1)])]))),?_⟩
 intro v y
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t300,t44,t45,t33,t32,t31,t30,t29,t28,t303] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph302 (from ProofSources/ModelLiteralC209Graph302.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor302_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t302 (v 0) (v 1)) := by
 refine ⟨(∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)]), (Semiterm.numeral 3)])]))),?_⟩
 intro v y
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t302,t44,t45,t33,t32,t31,t30,t29,t28,t303] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph322 (from ProofSources/ModelLiteralC209Graph322.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor322_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t322 (v 0) (v 1)) := by
 refine ⟨(∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)]), (Semiterm.numeral 2)])]))),?_⟩
 intro v y
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t322,t44,t45,t33,t32,t31,t30,t29,t28,t303] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph323 (from ProofSources/ModelLiteralC209Graph323.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor323_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t323 (v 0) (v 1) (v 2)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 let c322 := literalC209Constructor322_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 6), (Semiterm.bvar 0)]))))))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have h322 (z x0 x1:M) : c322.formula.Eval ![z,x0,x1] e ↔ z=t322 x0 x1 := c322.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t323,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299,h322] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph324 (from ProofSources/ModelLiteralC209Graph324.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor324_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t324 (v 0) (v 1) (v 2)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 let c302 := literalC209Constructor302_certificate (M:=M) e
 let c322 := literalC209Constructor322_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c302.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 6) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.bvar 0)]))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have h302 (z x0 x1:M) : c302.formula.Eval ![z,x0,x1] e ↔ z=t302 x0 x1 := c302.correct ![x0,x1] z
 have h322 (z x0 x1:M) : c322.formula.Eval ![z,x0,x1] e ↔ z=t322 x0 x1 := c322.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t324,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299,h302,h322] <;> norm_num
end ZF209.MM0ModelReplay
end


