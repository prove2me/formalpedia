-- Prove2me | Definitions.hex_e8.hex_0d.Def_ZF209Chunk29_g2u
-- name    : ZF209Chunk29_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:49:29.28134+00:00
-- url     : https://prove2.me/theorems/e80d2764-8d3c-5851-8752-ae96563b50d4
-- title:
--   ZF209Chunk29_g2u
-- statement:
--   ZF209Chunk29_g2u is a chunk in the ZF209 development, successor of the published ZF209Chunk28_g2u chunk. It develops exact context sub-predicates and sub-natural predicates, exact definability, source substitution, unary and full-rule formulas, fixed formula graphs and axiom formulas, schema rename graphs, and primitive recursion equations.

module

public import Definitions.hex_9a.hex_79.Def_ZF209Chunk28_g2u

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
/-! unit: ExactContextSubPredicate (from ProofSources/ExactContextSubPredicate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def contextSubFormula : 𝚺ᴬ₁.Semisentence 2 := memberOutputOne contextSubCodeGraph

lemma contextSubFormula_eval (x n : M) : contextSubFormula.val.Evalb ![x,n] ↔ modelContextSub x n := by
 change (memberOutputOne contextSubCodeGraph).val.Evalb ![x,n] ↔ modelContextSubCode x n=1
 rw [memberOutputOne_eval,contextSubCodeGraph_eval]
 exact eq_comm

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextSubNat (from ProofSources/ExactContextSubNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelContextSub_nat (n x : Nat) : modelContextSub n x ↔ sourceContextSub n x := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  by_cases hn : n=0
  · subst n
    simp [modelContextSub,modelContextSubCode_zero,sourceContextSub,sourceMember,decodeSourceList_zero]
  let a := (C209Soundness.unpair (n-1)).1
  let b := (C209Soundness.unpair (n-1)).2
  have hb : b<n := by have hh:=C209Soundness.unpair_right_le (n-1); dsimp [b]; omega
  have he : n=modelListCons a b := by
   rw [modelListCons,modelCantor_nat]
   dsimp [a,b]
   rw [C209Soundness.unpair_spec]
   omega
  rw [he,modelContextSub_cons,modelMember_nat,ih b hb]
  change (sourceMember a x ∧ sourceContextSub b x) ↔ sourceContextSub (modelListCons a b) x
  have hlist : decodeSourceList (modelListCons a b)=a::decodeSourceList b := by
   rw [← he,decodeSourceList]
   simp [hn,a,b]
  simp only [sourceContextSub,sourceMember,hlist,List.mem_cons]
  constructor
  · rintro ⟨ha,hb⟩ c (hc|hc)
    · simpa [hc] using ha
    · exact hb c hc
  · intro hh
    exact ⟨hh a (Or.inl rfl),fun c hc=>hh c (Or.inr hc)⟩
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactContextSubDefinability (from ProofSources/ExactContextSubDefinability.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma contextSubCodeGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelContextSubCode (M := M)) contextSubCodeGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact contextSubCodeGraph_eval _ _ _)

lemma contextSubFormula_defined : 𝚺ᴬ₁.DefinedRel (modelContextSub (M := M)) contextSubFormula := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact contextSubFormula_eval _ _)

instance modelContextSub_definable : 𝚺ᴬ₁-Relation (modelContextSub (M := M)) :=
 contextSubFormula_defined.to_definable

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceSubstNat (from ProofSources/ExactSourceSubstNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open C209Soundness

lemma substIndexValue_nat (d r i : Nat) :
 graphValue substIndexGraph substIndexGraph_total ![d,r,i]=sourceSubstIndex r d i := by
 apply (substIndexGraph_exact _ _ _ _).mp
 exact (graphValue_spec substIndexGraph substIndexGraph_total _ _).mpr rfl

lemma modelSourceSubst_nat (d r n : Nat) : modelSourceSubst d r n=sourceSubst d r n := by
 induction n using Nat.strong_induction_on generalizing d with
 | h n ih =>
  by_cases hn : n=0
  · subst n
    rw [modelSourceSubst_zero]
    simp [sourceSubst,sourceTransform]
  let t := n%8
  let a := (C209Soundness.unpair (n/8)).1
  let b := (C209Soundness.unpair (n/8)).2
  have ha : a<n := lt_of_le_of_lt (C209Soundness.unpair_left_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
  have hb : b<n := lt_of_le_of_lt (C209Soundness.unpair_right_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
  have he : n=modelSourceNode t a b := by
    rw [modelSourceNode_nat]
    unfold sourceNode
    dsimp [t,a,b]
    rw [C209Soundness.unpair_spec]
    omega
  have htG : radix8ResidueGraph.val.Evalb ![t,n] := (radix8ResidueGraph_nat _ _).mpr rfl
  have haG : sourceLeftGraph.val.Evalb ![a,n] := (sourceLeftGraph_nat _ _).mpr rfl
  have hbG : sourceRightGraph.val.Evalb ![b,n] := (sourceRightGraph_nat _ _).mpr rfl
  change modelSourceSubst d r n=sourceTransform (sourceSubstIndex r) d n
  rw [sourceTransform,dif_neg hn]
  change modelSourceSubst d r n =
   if t=1 then sourceNode 1 (sourceSubstIndex r d a) (sourceSubstIndex r d b)
   else if t=2 then sourceNode 2 (sourceSubstIndex r d a) (sourceSubstIndex r d b)
   else if t=3 then sourceNode 3 (sourceSubst d r a) (sourceSubst d r b)
   else if t=4 then sourceNode 4 (sourceSubst d r a) (sourceSubst d r b)
   else if t=5 then sourceNode 5 (sourceSubst d r a) (sourceSubst d r b)
   else if t=6 ∧ b=0 then sourceNode 6 (sourceSubst (d+1) r a) 0
   else if t=7 ∧ b=0 then sourceNode 7 (sourceSubst (d+1) r a) 0
   else 0
  by_cases h1 : t=1
  · have hm := modelSourceSubst_atomic d r t a b (Or.inl h1)
    rw [←he,modelSourceNode_nat,substIndexValue_nat,substIndexValue_nat] at hm
    simpa [h1] using hm
  by_cases h2 : t=2
  · have hm := modelSourceSubst_atomic d r t a b (Or.inr h2)
    rw [←he,modelSourceNode_nat,substIndexValue_nat,substIndexValue_nat] at hm
    simpa [h1,h2] using hm
  by_cases h3 : t=3
  · have hm := modelSourceSubst_binary d r t a b (Or.inl h3)
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3] using hm
  by_cases h4 : t=4
  · have hm := modelSourceSubst_binary d r t a b (Or.inr (Or.inl h4))
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3,h4] using hm
  by_cases h5 : t=5
  · have hm := modelSourceSubst_binary d r t a b (Or.inr (Or.inr h5))
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3,h4,h5] using hm
  by_cases h6 : t=6 ∧ b=0
  · have he' : n=modelSourceNode t a 0 := by simpa only [h6.2] using he
    have hm := modelSourceSubst_binder d r t a (Or.inl h6.1)
    rw [←he',modelSourceNode_nat,ih a ha (d+1)] at hm
    simpa [h1,h2,h3,h4,h5,h6] using hm
  by_cases h7 : t=7 ∧ b=0
  · have he' : n=modelSourceNode t a 0 := by simpa only [h7.2] using he
    have hm := modelSourceSubst_binder d r t a (Or.inr h7.1)
    rw [←he',modelSourceNode_nat,ih a ha (d+1)] at hm
    simpa [h1,h2,h3,h4,h5,h6,h7] using hm
  · have hbad : ¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0)) := by tauto
    have hm := modelSourceSubst_malformed d r n t a b htG haG hbG hbad
    simpa [h1,h2,h3,h4,h5,h6,h7] using hm

lemma sourceSubstGraph_nat (z d r n : Nat) :
 sourceSubstGraph.val.Evalb ![z,d,r,n] ↔ z=sourceSubst d r n := by
 rw [sourceSubstGraph_eval,modelSourceSubst_nat]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactUnaryFormula (from ProofSources/ExactUnaryFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
def unaryFormula : 𝚺ᴬ₁.Semisentence 2 := unaryFormulaWith contextSubFormula
def modelUnary (p r : M) := modelUnaryWith modelContextSub p r
lemma unaryFormula_defined : 𝚺ᴬ₁.DefinedRel (modelUnary (M:=M)) unaryFormula :=
 unaryFormulaWith_defined contextSubFormula modelContextSub contextSubFormula_defined
lemma unaryFormula_eval (p r : M) : unaryFormula.val.Evalb ![p,r] ↔ modelUnary p r := unaryFormula_defined.iff
lemma unaryFormula_nat (p r : Nat) : unaryFormula.val.Evalb ![p,r] ↔ sourceUnary p r := by
 rw [unaryFormula_eval]
 simp only [modelUnary,modelUnaryWith,sourceUnary,modelRowWf_nat,modelSequent_nat,modelSourceNode_nat,modelSourceContextShift_nat,modelSourceSubst_nat,modelContextSub_nat,modelListCons,modelCantor_nat,sourceCons]
 rfl
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactFullRuleFormula (from ProofSources/ExactFullRuleFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
def fullRuleFormula : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (baseFormula ⇜ ((Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (unaryFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberFormula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (binaryFormula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))))))
def modelFullRules (r xs : M) :=
 modelBase r ∨ (∃ p,modelMember p xs ∧ modelUnary p r) ∨
 ∃ p q,modelMember p xs ∧ modelMember q xs ∧ modelBinary p q r
lemma fullRuleFormula_defined : 𝚺ᴬ₁.DefinedRel (modelFullRules (M := M)) fullRuleFormula := .mk (by
 intro v
 simp [fullRuleFormula,modelFullRules,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
 Matrix.comp_vecCons',Matrix.empty_eq,baseFormula_defined.iff,memberFormula_defined.iff,
 unaryFormula_defined.iff,binaryFormula_defined.iff])
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactFixedFormulaGraph (from ProofSources/ExactFixedFormulaGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
def fixedNumberGraph (n : Nat) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral n)])
def fixedNodeGraph (tag : Nat) (a b : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (a ⇜ ((Semiterm.bvar 1) :> (![]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (b ⇜ ((Semiterm.bvar 0) :> (![]))) (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.numeral tag) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma fixedNumberGraph_eval (n : Nat) (z : M) : (fixedNumberGraph n).val.Evalb ![z] ↔ z=(n:M) := by
 simp [fixedNumberGraph,numeral_eq_natCast]
lemma fixedNodeGraph_eval (tag : Nat) (a b : 𝚺ᴬ₁.Semisentence 1) (z : M) :
 (fixedNodeGraph tag a b).val.Evalb ![z] ↔ ∃x y, a.val.Evalb ![x] ∧ b.val.Evalb ![y] ∧ z=modelSourceNode (tag:M) x y := by
 simp [fixedNodeGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
 Matrix.comp_vecCons',Matrix.empty_eq,ruleNode_defined.iff,numeral_eq_natCast]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]

def fixedFormulaGraph : Formula → 𝚺ᴬ₁.Semisentence 1
 | .bot => fixedNumberGraph 0
 | .mem i j => fixedNodeGraph 1 (fixedNumberGraph i) (fixedNumberGraph j)
 | .eq i j => fixedNodeGraph 2 (fixedNumberGraph i) (fixedNumberGraph j)
 | .and a b => fixedNodeGraph 3 (fixedFormulaGraph a) (fixedFormulaGraph b)
 | .or a b => fixedNodeGraph 4 (fixedFormulaGraph a) (fixedFormulaGraph b)
 | .imp a b => fixedNodeGraph 5 (fixedFormulaGraph a) (fixedFormulaGraph b)
 | .all a => fixedNodeGraph 6 (fixedFormulaGraph a) (fixedNumberGraph 0)
 | .ex a => fixedNodeGraph 7 (fixedFormulaGraph a) (fixedNumberGraph 0)
noncomputable def modelFixedFormula : Formula → M
 | .bot => 0
 | .mem i j => modelSourceNode 1 (i:M) (j:M)
 | .eq i j => modelSourceNode 2 (i:M) (j:M)
 | .and a b => modelSourceNode 3 (modelFixedFormula a) (modelFixedFormula b)
 | .or a b => modelSourceNode 4 (modelFixedFormula a) (modelFixedFormula b)
 | .imp a b => modelSourceNode 5 (modelFixedFormula a) (modelFixedFormula b)
 | .all a => modelSourceNode 6 (modelFixedFormula a) 0
 | .ex a => modelSourceNode 7 (modelFixedFormula a) 0
lemma fixedFormulaGraph_eval (f : Formula) (z : M) :
 (fixedFormulaGraph f).val.Evalb ![z] ↔ z=modelFixedFormula f := by
 induction f generalizing z <;>
 simp only [fixedFormulaGraph,modelFixedFormula,fixedNumberGraph_eval,fixedNodeGraph_eval,
 Nat.cast_ofNat,exists_eq_left',exists_eq_left,and_true] <;> simp_all
lemma modelFixedFormula_nat (f : Formula) : modelFixedFormula (M:=Nat) f=encodeFormula f := by
 induction f <;> simp_all [modelFixedFormula,encodeFormula,modelSourceNode_nat,sourceNode]
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactFixedAxiomFormula (from ProofSources/ExactFixedAxiomFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
def fixedFormulaListGraph : List Formula → 𝚺ᴬ₁.Semisentence 1
 | [] => .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.numeral 0), (Semiterm.numeral 1)])
 | f::fs => .mkSigma (@HVee.hVee _ _ _ Vee.instHVee ((fixedFormulaGraph f) ⇜ ((Semiterm.bvar 0) :> (![]))) ((fixedFormulaListGraph fs) ⇜ ((Semiterm.bvar 0) :> (![]))))
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma fixedFormulaListGraph_eval (fs : List Formula) (z : M) :
 (fixedFormulaListGraph fs).val.Evalb ![z] ↔ ∃f∈fs,z=modelFixedFormula f := by
 induction fs with
 | nil => simp [fixedFormulaListGraph]
 | cons f fs ih =>
  simp [fixedFormulaListGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.empty_eq]
  rw [fixedFormulaGraph_eval,ih]

def fixedAxiomList : List Formula := [fixedRefl,fixedSym,fixedTrans,fixedEqElem,fixedExt,
 fixedEmpty,fixedPair,fixedUnion,fixedPower,fixedOmega,fixedFoundation]
def fixedAxiomFormula : 𝚺ᴬ₁.Semisentence 1 := fixedFormulaListGraph fixedAxiomList
def modelFixedAxiom (z : M) := ∃f∈fixedAxiomList,z=modelFixedFormula f
lemma fixedAxiomFormula_defined : 𝚺ᴬ₁.DefinedPred (modelFixedAxiom (M:=M)) fixedAxiomFormula := .mk (by
 intro v
 have hv : v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact fixedFormulaListGraph_eval _ _)
lemma fixedAxiomFormula_nat (z : Nat) : fixedAxiomFormula.val.Evalb ![z] ↔ sourceZfrFixed z := by
 rw [fixedAxiomFormula,fixedFormulaListGraph_eval]
 simp [modelFixedFormula_nat,fixedAxiomList,sourceZfrFixed]
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSchemaRenameGraphs (from ProofSources/ExactSchemaRenameGraphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
def schemaRenameGraph (kind : SchemaMap) : 𝚺ᴬ₁.Semisentence 3 := GenericTransform.transformGraph (schemaIndexGraph kind)
noncomputable def modelSchemaRename (kind : SchemaMap) (d n : M) : M :=
 GenericTransform.modelTransform (schemaIndexGraph kind) (schemaIndexGraph_total kind) d n
lemma schemaRenameGraph_eval (kind : SchemaMap) (z d n : M) :
 (schemaRenameGraph kind).val.Evalb ![z,d,n] ↔ z=modelSchemaRename kind d n :=
 GenericTransform.transformGraph_eval _ _ _ _ _
lemma schemaRenameGraph_defined (kind : SchemaMap) : 𝚺ᴬ₁.DefinedFunction₂ (modelSchemaRename (M:=M) kind) (schemaRenameGraph kind) := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]; exact schemaRenameGraph_eval _ _ _ _)
lemma modelSchemaRename_nat (kind : SchemaMap) (d n : Nat) :
 modelSchemaRename kind d n=sourceRename (schemaMap kind) d n := by
 apply GenericTransform.modelTransform_nat
 intro d i
 have h := (graphValue_spec (schemaIndexGraph kind) (schemaIndexGraph_total kind) _ ![d,i]).mpr rfl
 exact ((schemaIndexGraph_eval kind _ d i).mp h).trans (modelSchemaIndex_nat kind d i)
end ZFR.ArithmeticRepresentation
end

section
/-! unit: PrimitiveRecursionEquations (from ProofSources/PrimitiveRecursionEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

end ZFR.ArithmeticRepresentation
end


