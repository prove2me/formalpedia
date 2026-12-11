-- Prove2me | Definitions.hex_87.hex_b3.Def_ZF209Chunk27_g2u
-- name    : ZF209Chunk27_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:44:54.475916+00:00
-- url     : https://prove2.me/theorems/87b32beb-ab6b-5ea0-b46e-e16d40fcba3e
-- title:
--   ZF209Chunk27_g2u
-- statement:
--   ZF209Chunk27_g2u is a chunk in the ZF209 development, successor of the published ZF209Chunk26_g2u chunk. It develops exact source-bound models and equations, substitution branch and step graphs, member step and code graphs.

module

public import Definitions.hex_0a.hex_d2.Def_ZF209Chunk26_g2u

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
/-! unit: ExactSourceBoundModel (from ProofSources/ExactSourceBoundModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def sourceBoundFormula : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceWfFormula ⇜ ((Semiterm.bvar 1) :> (![]))) (sourceShiftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def modelSourceBound (k n : M) : Prop := modelSourceWf n ∧ modelSourceShift k n=n

lemma sourceBoundFormula_eval (k n : M) :
 sourceBoundFormula.val.Evalb ![k,n] ↔ modelSourceBound k n := by
 simp [sourceBoundFormula,modelSourceBound,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',sourceWfFormula_defined.iff,sourceShiftGraph_defined.iff,eq_comm]

lemma sourceBoundFormula_defined : 𝚺ᴬ₁.DefinedRel (modelSourceBound (M := M)) sourceBoundFormula := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun x => Fin.elim0 x) j
 rw [hv]
 exact sourceBoundFormula_eval _ _)

instance modelSourceBound_definable : 𝚺ᴬ₁-Relation (modelSourceBound (M := M)) :=
 sourceBoundFormula_defined.to_definable

lemma modelSourceBound_zero (k : M) : modelSourceBound k 0 :=
 ⟨modelSourceWf_zero,modelSourceShift_zero k⟩

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelSourceBound_nat (k n : Nat) : modelSourceBound k n ↔ sourceBound k n := by
 rw [sourceBound_iff_shift_fixed]
 simp only [modelSourceBound,modelSourceWf_nat,modelSourceShift_nat]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma sourceBoundFormula_nat (k n : Nat) : sourceBoundFormula.val.Evalb ![k,n] ↔ sourceBound k n := by
 rw [sourceBoundFormula_eval,modelSourceBound_nat]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceBoundEquations (from ProofSources/ExactSourceBoundEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma bound_same_node_iff (t x y a b : M) (ht : t<8) :
 modelSourceNode t x y=modelSourceNode t a b ↔ x=a ∧ y=b := by
 constructor
 · intro h; have hi := modelSourceNode_injective t x y t a b ht ht h; exact hi.2
 · rintro ⟨rfl,rfl⟩; rfl

lemma modelShiftIndex_fixed (k i : M) :
 graphValue shiftIndexGraph shiftIndexGraph_total ![k,i]=i ↔ i<k := by
 calc
  _ ↔ i=graphValue shiftIndexGraph shiftIndexGraph_total ![k,i] := eq_comm
  _ ↔ shiftIndexGraph.val.Evalb ![i,k,i] := (graphValue_spec shiftIndexGraph shiftIndexGraph_total i ![k,i]).symm
  _ ↔ i<k := by simp [shiftIndexGraph,ne_of_lt (lt_add_one i)]

lemma modelSourceBound_atomic (k t a b : M) (hat : t=1 ∨ t=2) :
 modelSourceBound k (modelSourceNode t a b) ↔ a<k ∧ b<k := by
 have ht : t<8 := by
  rcases hat with h|h
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<8 by decide))
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (2:Nat)<8 by decide))
 have hp : 0<t := by rcases hat with h|h <;> rw [h] <;> simp
 have hn := modelSourceNode_pos_of_tag t a b hp
 unfold modelSourceBound
 rw [modelSourceWf_node t a b ht hn,modelSourceShift_atomic k t a b hat,
  bound_same_node_iff _ _ _ _ _ ht,modelShiftIndex_fixed,modelShiftIndex_fixed]
 rcases hat with h|h <;> subst t <;> simp

lemma modelSourceBound_binary (k t a b : M) (hbt : t=3 ∨ t=4 ∨ t=5) :
 modelSourceBound k (modelSourceNode t a b) ↔ modelSourceBound k a ∧ modelSourceBound k b := by
 have ht : t<8 := by
  rcases hbt with h|h|h
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (3:Nat)<8 by decide))
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (4:Nat)<8 by decide))
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (5:Nat)<8 by decide))
 have hp : 0<t := by
  rcases hbt with h|h|h
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<3 by decide))
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<4 by decide))
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<5 by decide))
 have hn := modelSourceNode_pos_of_tag t a b hp
 unfold modelSourceBound
 rw [modelSourceWf_node t a b ht hn,modelSourceShift_binary k t a b hbt,
  bound_same_node_iff _ _ _ _ _ ht]
 rcases hbt with h|h|h <;> subst t <;> simp [and_assoc,and_left_comm,and_comm]

lemma modelSourceBound_binder (k t a : M) (hqt : t=6 ∨ t=7) :
 modelSourceBound k (modelSourceNode t a 0) ↔ modelSourceBound (k+1) a := by
 have ht : t<8 := by
  rcases hqt with h|h
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (6:Nat)<8 by decide))
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (7:Nat)<8 by decide))
 have hp : 0<t := by
  rcases hqt with h|h
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<6 by decide))
  · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<7 by decide))
 have hn := modelSourceNode_pos_of_tag t a 0 hp
 unfold modelSourceBound
 rw [modelSourceWf_node t a 0 ht hn,modelSourceShift_binder k t a hqt,
  bound_same_node_iff _ _ _ _ _ ht]
 rcases hqt with h|h <;> subst t <;> simp

lemma modelSourceBound_node (k t a b : M) (ht : t<8) (hn : 0<modelSourceNode t a b) :
 modelSourceBound k (modelSourceNode t a b) ↔
 ((t=1 ∨ t=2) ∧ a<k ∧ b<k) ∨
 ((t=3 ∨ t=4 ∨ t=5) ∧ modelSourceBound k a ∧ modelSourceBound k b) ∨
 ((t=6 ∨ t=7) ∧ b=0 ∧ modelSourceBound (k+1) a) := by
 by_cases hat : t=1 ∨ t=2
 · rw [modelSourceBound_atomic k t a b hat]
   rcases hat with h|h <;> subst t <;> simp
 by_cases hbt : t=3 ∨ t=4 ∨ t=5
 · rw [modelSourceBound_binary k t a b hbt]
   rcases hbt with h|h|h <;> subst t <;> simp
 by_cases hqt : (t=6 ∨ t=7) ∧ b=0
 · obtain ⟨hqt,rfl⟩ := hqt
   rw [modelSourceBound_binder k t a hqt]
   rcases hqt with h|h <;> subst t <;> simp
 constructor
 · intro h
   have hw := (modelSourceWf_node t a b ht hn).mp h.1
   rcases hw with h|⟨h,_,_⟩|⟨h,hb,_⟩
   · exact False.elim (hat h)
   · exact False.elim (hbt h)
   · exact False.elim (hqt ⟨h,hb⟩)
 · intro h
   rcases h with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,hb,_⟩
   · exact False.elim (hat h)
   · exact False.elim (hbt h)
   · exact False.elim (hqt ⟨h,hb⟩)

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSubstBranchGraph (from ProofSources/ExactSubstBranchGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

/-- Literal source-transform branch computation, with prior values in an HFS history.
The index graph is supplied explicitly; no recursive result is assumed. -/
def substTransformBranchGraph (idx : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 8 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 0)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 2)])) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (idx ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 9) :> ((Semiterm.bvar 7) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (idx ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 9) :> ((Semiterm.bvar 8) :> (![])))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 3)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 4)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 5)]))) (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 10) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 2) :> (![]))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 6)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 7)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 6), (Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 4), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> (![])))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 1)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 2)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 3)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 4)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 5)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 6)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 7)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 6), (Semiterm.numeral 0)])))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma substTransformBranchGraph_eval (idx : 𝚺ᴬ₁.Semisentence 4)
 (hi : GraphTotalIn (M := M) idx) (z h d n t a b r : M) :
 (substTransformBranchGraph idx).val.Evalb ![z,h,d,n,t,a,b,r] ↔
 (n=0 ∧ z=0) ∨ (n≠0 ∧ (
 ((t=1 ∨ t=2) ∧ z=modelSourceNode t (graphValue idx hi ![d,r,a]) (graphValue idx hi ![d,r,b])) ∨
 ((t=3 ∨ t=4 ∨ t=5) ∧ z=modelSourceNode t (znth h (modelCantor d a)) (znth h (modelCantor d b))) ∨
 ((t=6 ∨ t=7) ∧ b=0 ∧ z=modelSourceNode t (znth h (modelCantor (d+1) a)) 0) ∨
 (¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0)) ∧ z=0))) := by
 simp [substTransformBranchGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,graphValue_spec idx hi,sourceNodeGraph_eval,
   modelCantor_defined.iff,znth_defined.iff,numeral_eq_natCast]
 simp [sourceNodeGraph,modelCantor_defined.iff,modelSourceNode,numeral_eq_natCast]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp
 by_cases h6 : t=6 <;> by_cases h7 : t=7 <;> simp [h6,h7]

lemma substTransformBranchGraph_total (idx : 𝚺ᴬ₁.Semisentence 4)
 (hi : GraphTotalIn (M := M) idx) : GraphTotalIn (M := M) (substTransformBranchGraph idx) := by
 intro v
 have hv : v=![v 0,v 1,v 2,v 3,v 4,v 5,v 6] := by
   funext i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => Fin.elim0 i) i
 rw [hv]
 simp only [substTransformBranchGraph_eval idx hi]
 by_cases hn : v 2=0
 · simp [hn]
 · by_cases h1 : v 3=1
   · simp [hn,h1]
   · by_cases h2 : v 3=2
     · simp [hn,h1,h2]
     · by_cases h3 : v 3=3
       · simp [hn,h1,h2,h3]
       · by_cases h4 : v 3=4
         · simp [hn,h1,h2,h3,h4]
         · by_cases h5 : v 3=5
           · simp [hn,h1,h2,h3,h4,h5]
           · by_cases h6 : v 3=6
             · by_cases hb : v 5=0 <;> simp [hn,h1,h2,h3,h4,h5,h6,hb]
             · by_cases h7 : v 3=7
               · by_cases hb : v 5=0 <;> simp [hn,h1,h2,h3,h4,h5,h6,h7,hb]
               · simp [hn,h1,h2,h3,h4,h5,h6,h7]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSubstStepGraph (from ProofSources/ExactSubstStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def substTransformStepGraph (idx : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 7) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 7) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (radix8ResidueGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceLeftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceRightGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) ((substTransformBranchGraph idx) ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 8) :> (![]))))))))))))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelSubstTransformStep (idx : 𝚺ᴬ₁.Semisentence 4)
 (hi : GraphTotalIn (M := M) idx) (h i r : M) : M :=
 let d := graphValue unpairLeftGraph unpairLeftGraph_total ![i]
 let n := graphValue unpairRightGraph unpairRightGraph_total ![i]
 let t := graphValue radix8ResidueGraph radix8ResidueGraph_total ![n]
 let a := graphValue sourceLeftGraph sourceLeftGraph_total ![n]
 let b := graphValue sourceRightGraph sourceRightGraph_total ![n]
 graphValue (substTransformBranchGraph idx) (substTransformBranchGraph_total idx hi) ![h,d,n,t,a,b,r]

lemma substTransformStepGraph_eval (idx : 𝚺ᴬ₁.Semisentence 4)
 (hi : GraphTotalIn (M := M) idx) (z h i r : M) :
 (substTransformStepGraph idx).val.Evalb ![z,h,i,r] ↔ z=modelSubstTransformStep idx hi h i r := by
 simp [substTransformStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,
   graphValue_spec unpairLeftGraph unpairLeftGraph_total,
   graphValue_spec unpairRightGraph unpairRightGraph_total,
   graphValue_spec radix8ResidueGraph radix8ResidueGraph_total,
   graphValue_spec sourceLeftGraph sourceLeftGraph_total,
   graphValue_spec sourceRightGraph sourceRightGraph_total,
   graphValue_spec (substTransformBranchGraph idx) (substTransformBranchGraph_total idx hi),modelSubstTransformStep]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]

lemma substTransformStepGraph_total (idx : 𝚺ᴬ₁.Semisentence 4)
 (hi : GraphTotalIn (M := M) idx) : GraphTotalIn (M := M) (substTransformStepGraph idx) := by
 intro v
 have hv : v=![v 0,v 1,v 2] := by funext i; refine Fin.cases rfl (fun j => ?_) i; refine Fin.cases rfl (fun j => ?_) j; exact Fin.cases rfl (fun x => Fin.elim0 x) j
 rw [hv]
 simp only [substTransformStepGraph_eval idx hi]
 exact ⟨_,rfl,fun _ h => h⟩

/-- This explicit graph, unlike a choice of PR representation, has the literal
source branch equations. Correctness of history lookup is established separately. -/
noncomputable def sourceSubstHistory : PR.Construction M (historyBlueprint (substTransformStepGraph substIndexGraph)) :=
 historyConstruction (substTransformStepGraph substIndexGraph) (substTransformStepGraph_total substIndexGraph substIndexGraph_total)

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceSubstModel (from ProofSources/ExactSourceSubstModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelSourceSubst (d r n : M) : M :=
 let i := modelCantor d n
 znth ((sourceSubstHistory (M := M)).result ![r] (i+1)) i

lemma modelSourceSubst_step (d r n : M) : modelSourceSubst d r n =
 modelSubstTransformStep substIndexGraph substIndexGraph_total
   ((sourceSubstHistory (M := M)).result ![r] (modelCantor d n)) (modelCantor d n) r := by
 unfold modelSourceSubst
 rw [show sourceSubstHistory (M := M)=historyConstruction (substTransformStepGraph substIndexGraph)
   (substTransformStepGraph_total substIndexGraph substIndexGraph_total) from rfl]
 rw [history_last]
 apply (substTransformStepGraph_eval substIndexGraph substIndexGraph_total _ _ _ _).mp
 exact (graphValue_spec (substTransformStepGraph substIndexGraph)
   (substTransformStepGraph_total substIndexGraph substIndexGraph_total) _ _).mpr rfl

lemma modelSourceSubst_lookup (d r n w : M) (hi : modelCantor d n<w) :
 znth ((sourceSubstHistory (M := M)).result ![r] w) (modelCantor d n)=modelSourceSubst d r n := by
 exact history_stable (substTransformStepGraph substIndexGraph)
   (substTransformStepGraph_total substIndexGraph substIndexGraph_total) ![r]
   (modelCantor d n) (modelCantor d n+1) w (lt_add_one _) (succ_le_iff_lt.mpr hi)

def sourceSubstGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint (substTransformStepGraph substIndexGraph)).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 4) :> (![]))))) (znthDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))))))

lemma sourceSubstGraph_eval (z d r n : M) : sourceSubstGraph.val.Evalb ![z,d,r,n] ↔ z=modelSourceSubst d r n := by
 let c := sourceSubstHistory (M := M)
 simp [sourceSubstGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,modelCantor_defined.iff,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 simp [modelSourceSubst]
 rfl

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceSubstEquations (from ProofSources/ExactSourceSubstEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelSourceSubst_branch (d r n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n]) :
 (substTransformBranchGraph substIndexGraph).val.Evalb
 ![modelSourceSubst d r n, (sourceSubstHistory (M := M)).result ![r] (modelCantor d n),d,n,t,a,b,r] := by
 have he := modelSourceSubst_step d r n
 unfold modelSubstTransformStep at he
 have hd : graphValue unpairLeftGraph unpairLeftGraph_total ![modelCantor d n]=d := modelUnpairLeft_pair d n
 have hn : graphValue unpairRightGraph unpairRightGraph_total ![modelCantor d n]=n := modelUnpairRight_pair d n
 rw [hd,hn] at he
 dsimp only at he
 have ht' := (graphValue_spec radix8ResidueGraph radix8ResidueGraph_total t ![n]).mp ht
 have ha' := (graphValue_spec sourceLeftGraph sourceLeftGraph_total a ![n]).mp ha
 have hb' := (graphValue_spec sourceRightGraph sourceRightGraph_total b ![n]).mp hb
 rw [←ht',←ha',←hb'] at he
 exact (graphValue_spec (substTransformBranchGraph substIndexGraph)
   (substTransformBranchGraph_total substIndexGraph substIndexGraph_total) _ _).mpr he

lemma modelSourceSubst_zero (d r : M) : modelSourceSubst d r 0=0 := by
 obtain ⟨t,ht,_⟩ := radix8ResidueGraph_total (M := M) ![0]
 obtain ⟨a,ha,_⟩ := sourceLeftGraph_total (M := M) ![0]
 obtain ⟨b,hb,_⟩ := sourceRightGraph_total (M := M) ![0]
 have h := (substTransformBranchGraph_eval substIndexGraph substIndexGraph_total _ _ _ _ _ _ _ _).mp
   (modelSourceSubst_branch d r 0 t a b ht ha hb)
 simpa using h

lemma modelSourceSubst_node_branch (d r t a b : M) (ht : t<8) :
 (substTransformBranchGraph substIndexGraph).val.Evalb
 ![modelSourceSubst d r (modelSourceNode t a b),
 (sourceSubstHistory (M := M)).result ![r] (modelCantor d (modelSourceNode t a b)),
 d,modelSourceNode t a b,t,a,b,r] := by
 obtain ⟨ht,ha,hb⟩ := source_decoder_node t a b ht
 exact modelSourceSubst_branch d r _ _ _ _ ht ha hb

lemma modelSubstSourceNode_pos_of_tag (t a b : M) (ht : 0<t) : 0<modelSourceNode t a b :=
 lt_of_lt_of_le ht (by simp [modelSourceNode])

lemma modelSourceSubst_binary_left (d r t a b : M) (hn : 0<modelSourceNode t a b) :
 znth ((sourceSubstHistory (M := M)).result ![r] (modelCantor d (modelSourceNode t a b)))
  (modelCantor d a)=modelSourceSubst d r a := by
 apply modelSourceSubst_lookup
 apply modelCantor_sum_lt
 simpa only [add_comm] using (_root_.add_lt_add_left (modelSourceNode_left_lt t a b hn) d)

lemma modelSourceSubst_binary_right (d r t a b : M) (hn : 0<modelSourceNode t a b) :
 znth ((sourceSubstHistory (M := M)).result ![r] (modelCantor d (modelSourceNode t a b)))
  (modelCantor d b)=modelSourceSubst d r b := by
 apply modelSourceSubst_lookup
 apply modelCantor_sum_lt
 simpa only [add_comm] using (_root_.add_lt_add_left (modelSourceNode_right_lt t a b hn) d)

lemma modelSourceSubst_binary (d r t a b : M) (ht : t=3 ∨ t=4 ∨ t=5) :
 modelSourceSubst d r (modelSourceNode t a b)=modelSourceNode t (modelSourceSubst d r a) (modelSourceSubst d r b) := by
 have hp : 0<t := by
   rcases ht with h|h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<3 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<4 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<5 by decide))
 have hb : t<8 := by
   rcases ht with h|h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (3:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (4:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (5:Nat)<8 by decide))
 have hn := modelSubstSourceNode_pos_of_tag t a b hp
 have h := (substTransformBranchGraph_eval substIndexGraph substIndexGraph_total _ _ _ _ _ _ _ _).mp
   (modelSourceSubst_node_branch d r t a b hb)
 rw [modelSourceSubst_binary_left d r t a b hn,modelSourceSubst_binary_right d r t a b hn] at h
 rcases ht with htag|htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h

lemma modelSourceSubst_atomic (d r t a b : M) (ht : t=1 ∨ t=2) :
 modelSourceSubst d r (modelSourceNode t a b)=modelSourceNode t
   (graphValue substIndexGraph substIndexGraph_total ![d,r,a])
   (graphValue substIndexGraph substIndexGraph_total ![d,r,b]) := by
 have hp : 0<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<1 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<2 by decide))
 have hb : t<8 := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (2:Nat)<8 by decide))
 have hn := modelSubstSourceNode_pos_of_tag t a b hp
 have h := (substTransformBranchGraph_eval substIndexGraph substIndexGraph_total _ _ _ _ _ _ _ _).mp
   (modelSourceSubst_node_branch d r t a b hb)
 rcases ht with htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h

lemma modelSourceSubst_binder (d r t a : M) (ht : t=6 ∨ t=7) :
 modelSourceSubst d r (modelSourceNode t a 0)=modelSourceNode t (modelSourceSubst (d+1) r a) 0 := by
 have hp : 0<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<6 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<7 by decide))
 have hb : t<8 := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (6:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (7:Nat)<8 by decide))
 have hgt : 1<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<6 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<7 by decide))
 have hn := modelSubstSourceNode_pos_of_tag t a 0 hp
 have h := (substTransformBranchGraph_eval substIndexGraph substIndexGraph_total _ _ _ _ _ _ _ _).mp
   (modelSourceSubst_node_branch d r t a 0 hb)
 rw [modelSourceSubst_lookup (d+1) r a _ (modelBinderIndex_descent d t a hgt)] at h
 rcases ht with htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h


lemma modelSourceSubst_malformed (d r n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n])
 (hbad : ¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0))) :
 modelSourceSubst d r n=0 := by
 have h := (substTransformBranchGraph_eval substIndexGraph substIndexGraph_total _ _ _ _ _ _ _ _).mp
   (modelSourceSubst_branch d r n t a b ht ha hb)
 rcases h with ⟨_,hz⟩|⟨_,h⟩
 · exact hz
 rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,hb,_⟩|⟨_,hz⟩
 · exfalso; apply hbad; rcases h with h|h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
 · exfalso; apply hbad; rcases h with h|h|h
   · exact Or.inr (Or.inr (Or.inl h))
   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
 · exact False.elim (hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,hb⟩))))))
 · exact hz

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceSubstSentences (from ProofSources/ExactSourceSubstSentences.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma sourceSubstGraph_defined : 𝚺ᴬ₁.DefinedFunction₃ (modelSourceSubst (M := M)) sourceSubstGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2,v 3] := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 exact sourceSubstGraph_eval _ _ _ _)

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactMemberStepGraph (from ProofSources/ExactMemberStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def memberStepGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)])) (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 6)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 1)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 6)])) (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 0)])))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma memberStepGraph_eval (z h n x : M) : memberStepGraph.val.Evalb ![z,h,n,x] ↔
 (n=0 ∧ z=0) ∨ (n≠0 ∧
 (((modelListHead n=x ∨ znth h (modelListTail n)=1) ∧ z=1) ∨
 ((modelListHead n≠x ∧ znth h (modelListTail n)≠1) ∧ z=0))) := by
 simp [memberStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
  funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp [listHeadGraph_eval,listTailGraph_eval]

lemma memberStepGraph_total : GraphTotalIn (M := M) memberStepGraph := by
 classical
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 simp only [memberStepGraph_eval]
 by_cases hn : v 1=0
 · simp [hn]
 · by_cases ha : modelListHead (v 1)=v 2 <;>
   by_cases hb : znth (v 0) (modelListTail (v 1))=1 <;> simp [hn,ha,hb]

noncomputable def memberHistory : PR.Construction M (historyBlueprint memberStepGraph) :=
 historyConstruction memberStepGraph memberStepGraph_total
noncomputable def modelMemberCode (x n : M) : M := znth (memberHistory.result ![x] (n+1)) n
def modelMember (x n : M) : Prop := modelMemberCode x n=1

lemma modelMember_step (x n : M) : memberStepGraph.val.Evalb
 ![modelMemberCode x n, memberHistory.result ![x] n,n,x] := by
 unfold modelMemberCode memberHistory
 rw [history_last]
 exact (graphValue_spec memberStepGraph memberStepGraph_total _ _).mpr rfl

lemma modelMember_lookup (x n w : M) (hn : n<w) :
 znth (memberHistory.result ![x] w) n=modelMemberCode x n :=
 history_stable memberStepGraph memberStepGraph_total ![x] n (n+1) w
   (lt_add_one _) (succ_le_iff_lt.mpr hn)

lemma modelMemberCode_zero (x : M) : modelMemberCode x 0=0 := by
 have h := (memberStepGraph_eval _ _ _ _).mp (modelMember_step x 0)
 simpa using h

lemma modelMember_cons (x a b : M) : modelMember x (modelListCons a b) ↔ a=x ∨ modelMember x b := by
 have h := (memberStepGraph_eval _ _ _ _).mp (modelMember_step x (modelListCons a b))
 have hn : 0<modelListCons a b := by simp [modelListCons]
 have hb : b<modelListCons a b := by
   have hh := modelListTail_lt (modelListCons a b) hn
   simpa only [modelListTail_cons] using hh
 rw [modelListHead_cons,modelListTail_cons,modelMember_lookup x b _ hb] at h
 have h' := h.resolve_left (by rintro ⟨hz,_⟩; exact (ne_of_gt hn) hz)
 unfold modelMember
 rcases h'.2 with ⟨hp,hz⟩|⟨hp,hz⟩
 · simp [hz,hp]
 · simp [hz,hp.1,hp.2]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactMemberCodeGraph (from ProofSources/ExactMemberCodeGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelMemberCode_boolean (x n : M) : modelMemberCode x n=0 ∨ modelMemberCode x n=1 := by
 have h := (memberStepGraph_eval _ _ _ _).mp (modelMember_step x n)
 rcases h with ⟨_,h⟩|⟨_,⟨_,h⟩|⟨_,h⟩⟩
 · exact Or.inl h
 · exact Or.inr h
 · exact Or.inl h

def memberCodeGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint memberStepGraph).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 3), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 2) :> (![]))))) (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))

lemma memberCodeGraph_eval (z x n : M) : memberCodeGraph.val.Evalb ![z,x,n] ↔ z=modelMemberCode x n := by
 let c := memberHistory (M := M)
 simp [memberCodeGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 change z=znth (c.result ![x] (n+1)) n ↔ z=modelMemberCode x n
 rfl

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactMemberNat (from ProofSources/ExactMemberNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelMember_nat (x n : Nat) : modelMember x n ↔ sourceMember x n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  by_cases hn : n=0
  · subst n
    simp [modelMember,modelMemberCode_zero,sourceMember,decodeSourceList_zero]
  let a := (C209Soundness.unpair (n-1)).1
  let b := (C209Soundness.unpair (n-1)).2
  have hb : b<n := by have hh:=C209Soundness.unpair_right_le (n-1); dsimp [b]; omega
  have he : n=modelListCons a b := by
   rw [modelListCons,modelCantor_nat]
   dsimp [a,b]
   rw [C209Soundness.unpair_spec]
   omega
  have hm : modelMember x n ↔ a=x ∨ modelMember x b := by
   rw [he,modelMember_cons]
  rw [hm,ih b hb]
  change (a=x ∨ x∈decodeSourceList b) ↔ x∈decodeSourceList n
  have hlist : decodeSourceList n=a::decodeSourceList b := by
   rw [decodeSourceList]
   simp [hn,a,b]
  rw [hlist]
  simp only [List.mem_cons,eq_comm]


end ZFR.ArithmeticRepresentation
end


