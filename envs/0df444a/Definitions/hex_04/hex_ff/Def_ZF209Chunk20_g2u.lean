-- Prove2me | Definitions.hex_04.hex_ff.Def_ZF209Chunk20_g2u
-- name    : ZF209Chunk20_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:17:26.357861+00:00
-- url     : https://prove2.me/theorems/04ff2df5-373f-54ae-982c-bce9082574cf
-- title:
--   ZF209Chunk20_g2u
-- statement:
--   ZF209Chunk20_g2u (run349, task d, ZF20-successor fresh restage); predecessor 19_g2u job a62b0f8c PUBLISHED run349 GET-once tid eec7f340-840f-58c0-855f-d963e49367c7 (posted run348 PENDING, PUBLISHED run349; server definitions sha f1d4dd7b == canonical 19_g2u asserted; earlier preds 18_g2u run348 etc PUBLISHED not re-GET). Fresh-dir restage run349 of staged 20_g2t 392b479f 35444B rechecked run349: L3 Def_ZF209Chunk19_g2t->Def_ZF209Chunk19_g2u (+0B; other published preds transitive via 19_g2u per staged L-lines, task clause d list); body byte-identical (line-diff L3 only asserted); FULL64 03cd787f 35444B ==fresh metadata, chunk==solution, bans 0 incl prelude+macro lexical, byte-identical sandbox (wave6/zf209/sandbox/Definitions/Def_ZF209Chunk20_g2u.lean), own olean-deleted lake build EXIT0 wall 5s (1000 jobs, pred 19_g2u olean present) run349 <=180s. One step only: then 21->...->46 one step/run cont-26 topo (47_g2 after 46_g2t; 48_g2r after 47_g2; 120_g2t c1c679cf->121_g2t 2dab0fab at topo turns + 121 repoint fresh-dir own EXIT0).

module

public import Definitions.hex_ee.hex_c7.Def_ZF209Chunk19_g2u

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
/-! unit: ExactListDecoderGraphs (from ProofSources/ExactListDecoderGraphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def predecessorGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]), (Semiterm.bvar 1)])))
def listHeadGraph : 𝚺ᴬ₁.Semisentence 2 := compositionGraph unpairLeftGraph (fun _ : Fin 1 => predecessorGraph)
def listTailGraph : 𝚺ᴬ₁.Semisentence 2 := compositionGraph unpairRightGraph (fun _ : Fin 1 => predecessorGraph)
def listConsGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma predecessorGraph_eval (p n : M) : predecessorGraph.val.Evalb ![p,n] ↔
 (n=0 ∧ p=0) ∨ (n≠0 ∧ p+1=n) := by simp [predecessorGraph]

lemma predecessorGraph_total : GraphTotalIn (M := M) predecessorGraph := by
 intro v
 have hv : v=![v 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 rw [hv]
 by_cases hn : v 0=0
 · refine ⟨0,?_,?_⟩ <;> simp [predecessorGraph,hn]
 · obtain ⟨p,hp⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr hn)
   refine ⟨p,?_,?_⟩
   · exact (predecessorGraph_eval _ _).mpr (Or.inr ⟨hn,hp.symm⟩)
   · intro q hq
     have hq' : q+1=v 0 := by simpa [predecessorGraph,hn] using hq
     exact add_right_cancel (hq'.trans hp)

noncomputable def modelListCons (a b : M) : M := modelCantor a b+1
noncomputable def modelPredecessor (n : M) : M := graphValue predecessorGraph predecessorGraph_total ![n]
noncomputable def modelListHead (n : M) : M := modelUnpairLeft (modelPredecessor n)
noncomputable def modelListTail (n : M) : M := modelUnpairRight (modelPredecessor n)

lemma predecessorGraph_value (p n : M) : predecessorGraph.val.Evalb ![p,n] ↔ p=modelPredecessor n :=
 graphValue_spec predecessorGraph predecessorGraph_total p ![n]

lemma modelPredecessor_succ (p : M) : modelPredecessor (p+1)=p := by
 symm
 apply (predecessorGraph_value _ _).mp
 exact (predecessorGraph_eval _ _).mpr (Or.inr ⟨ne_of_gt (by simp),rfl⟩)

lemma modelPredecessor_of_pos (n : M) (hn : 0<n) : modelPredecessor n+1=n := by
 have h := (predecessorGraph_eval (modelPredecessor n) n).mp ((predecessorGraph_value (modelPredecessor n) n).mpr rfl)
 rcases h with ⟨hz,_⟩|⟨_,hs⟩
 · exact False.elim ((ne_of_gt hn) hz)
 · exact hs

lemma listConsGraph_eval (n a b : M) : listConsGraph.val.Evalb ![n,a,b] ↔ n=modelListCons a b := by
 simp [listConsGraph,modelCantor_defined.iff,modelListCons]

lemma modelListHead_cons (a b : M) : modelListHead (modelListCons a b)=a := by
 simp only [modelListHead,modelListCons,modelPredecessor_succ,modelUnpairLeft_pair]
lemma modelListTail_cons (a b : M) : modelListTail (modelListCons a b)=b := by
 simp only [modelListTail,modelListCons,modelPredecessor_succ,modelUnpairRight_pair]

lemma modelList_reconstruct (n : M) (hn : 0<n) : modelListCons (modelListHead n) (modelListTail n)=n := by
 rw [modelListCons,modelListHead,modelListTail,modelUnpair_reconstruct,modelPredecessor_of_pos n hn]

lemma modelListHead_lt (n : M) (hn : 0<n) : modelListHead n<n := by
 have h := modelCantor_left_le (modelListHead n) (modelListTail n)
 have hr : modelCantor (modelListHead n) (modelListTail n)+1=n := modelList_reconstruct n hn
 exact lt_of_le_of_lt h (lt_of_lt_of_eq (lt_add_one _) hr)
lemma modelListTail_lt (n : M) (hn : 0<n) : modelListTail n<n := by
 have h := modelCantor_right_le (modelListHead n) (modelListTail n)
 have hr : modelCantor (modelListHead n) (modelListTail n)+1=n := modelList_reconstruct n hn
 exact lt_of_le_of_lt h (lt_of_lt_of_eq (lt_add_one _) hr)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma predecessorGraph_nat (p n : Nat) : predecessorGraph.val.Evalb ![p,n] ↔ p=n-1 := by
 rw [predecessorGraph_eval]
 change ((n=0 ∧ p=0) ∨ (n≠0 ∧ p+1=n)) ↔ p=n-1
 omega

lemma listHeadGraph_eval (a n : M) : listHeadGraph.val.Evalb ![a,n] ↔ a=modelListHead n := by
 rw [listHeadGraph,unaryCompositionGraph_eval]
 simp only [graphValue_spec unpairLeftGraph unpairLeftGraph_total,predecessorGraph_value]
 simp [modelListHead,modelUnpairLeft]

lemma listTailGraph_eval (b n : M) : listTailGraph.val.Evalb ![b,n] ↔ b=modelListTail n := by
 rw [listTailGraph,unaryCompositionGraph_eval]
 simp only [graphValue_spec unpairRightGraph unpairRightGraph_total,predecessorGraph_value]
 simp [modelListTail,modelUnpairRight]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelPredecessor_nat (n : Nat) : modelPredecessor n=n-1 :=
 (predecessorGraph_nat _ _).mp ((predecessorGraph_value _ _).mpr rfl)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelListHead_nat (n : Nat) : modelListHead n=(C209Soundness.unpair (n-1)).1 := by
 rw [modelListHead,modelPredecessor_nat,modelUnpairLeft_nat]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelListTail_nat (n : Nat) : modelListTail n=(C209Soundness.unpair (n-1)).2 := by
 rw [modelListTail,modelPredecessor_nat,modelUnpairRight_nat]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: LiteralPredecessorModelAlignment (from ProofSources/LiteralPredecessorModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalSubOne_modelPredecessor (n : M) : t46 n 1=modelPredecessor n := by
 apply (predecessorGraph_value _ _).mp
 apply (predecessorGraph_eval _ _).mpr
 by_cases hn:n=0
 · subst n; exact Or.inl ⟨rfl,p962 1⟩
 · refine Or.inr ⟨hn,?_⟩
   simpa only [t10,t29,t30,t28,zero_add] using p880 n hn
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelCourseOfValues (from ProofSources/ModelCourseOfValues.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Bounding.HierarchySymbol
namespace ZFR.ArithmeticRepresentation

def historyBlueprint {k} (step : 𝚺ᴬ₁.Semisentence (k+3)) : PR.Blueprint k where
 zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
 succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (step ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 4)))))) (seqConsDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def historyConstruction {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) : PR.Construction M (historyBlueprint step) where
 zero := fun _ => 0
 succ := fun v i h => h ⁀' graphValue step hs (h :> i :> v)
 zero_defined := .mk (by intro v; simp [historyBlueprint])
 succ_defined := .mk (by
   intro v
   simp [historyBlueprint,Semiformula.eval_rew,Empty.eq_elim,Function.comp_def,
     Matrix.comp_vecCons',seqCons_defined.iff]
   change (∃ x, step.val.Evalb (x :> v 1 :> v 2 :> fun i => v i.succ.succ.succ) ∧ _) ↔ _
   simp only [graphValue_spec step hs]
   simp)

lemma history_seq_length {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) (u : M) :
 Seq ((historyConstruction step hs).result v u) ∧ lh ((historyConstruction step hs).result v u)=u := by
 let c := historyConstruction step hs
 induction u using ISigma1.sigma1_succ_induction
 · have hf : 𝚺ᴬ₁.DefinableFunction (fun w : Fin 1 → M => c.result v (w 0)) := by
     have h := c.result_definable.substitution (f := fun i (w : Fin 1 → M) => (w 0 :> v) i) (by
       intro i
       refine Fin.cases ?_ (fun j => ?_) i
       · exact DefinableFunction.var 0
       · exact DefinableFunction.const (v j))
     simpa using h
   change 𝚺ᴬ₁-Predicate (fun u => Seq (c.result v u) ∧ lh (c.result v u)=u)
   have hseq := Definable.comp₁ (Γ := 𝚺) (P := Seq) hf
   have hlh := DefinableFunction₁.comp (Γ := 𝚺) (F := lh) hf
   exact hseq.and (Definable.comp₂ (P := Eq) hlh (DefinableFunction.var 0))
 case zero =>
   rw [PR.Construction.result_zero]
   change Seq (0:M) ∧ lh (0:M)=0
   simpa [emptyset_def] using And.intro (seq_empty (V := M)) (lh_empty (V := M))
 case succ u ih =>
   rw [PR.Construction.result_succ]
   change Seq (c.result v u ⁀' _) ∧ lh (c.result v u ⁀' _)=u+1
   exact ⟨ih.1.seqCons _,by rw [ih.1.lh_seqCons,ih.2]⟩

lemma history_last {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) (u : M) :
 znth ((historyConstruction step hs).result v (u+1)) u =
 graphValue step hs ((historyConstruction step hs).result v u :> u :> v) := by
 let c := historyConstruction step hs
 have ih := history_seq_length step hs v u
 rw [PR.Construction.result_succ]
 change znth (c.result v u ⁀' _) u=_
 apply (ih.1.seqCons _).znth_eq_of_mem
 simp [seqCons,ih.2]

lemma history_old {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) (u i : M) (hi : i<u) :
 znth ((historyConstruction step hs).result v (u+1)) i =
 znth ((historyConstruction step hs).result v u) i := by
 let c := historyConstruction step hs
 have ih := history_seq_length step hs v u
 have hm := ih.1.znth (show i < lh (c.result v u) by change i < lh ((historyConstruction step hs).result v u); rw [ih.2]; exact hi)
 rw [PR.Construction.result_succ]
 change znth (c.result v u ⁀' _) i=_
 apply (ih.1.seqCons _).znth_eq_of_mem
 simp [seqCons,hm]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ModelCourseOfValuesEquations (from ProofSources/ModelCourseOfValuesEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Bounding.HierarchySymbol
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma history_result_definable {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) :
 𝚺ᴬ₁.DefinableFunction₁ ((historyConstruction step hs).result v) := by
 let c := historyConstruction step hs
 have h := c.result_definable.substitution (f := fun i (w : Fin 1 → M) => (w 0 :> v) i) (by
   intro i
   refine Fin.cases ?_ (fun j => ?_) i
   · exact DefinableFunction.var 0
   · exact DefinableFunction.const (v j))
 simpa using h

lemma history_stable {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) (i u w : M)
 (hi : i<u) (hu : u≤w) :
 znth ((historyConstruction step hs).result v w) i =
 znth ((historyConstruction step hs).result v u) i := by
 have hd := history_result_definable step hs v
 have h : ∀ w : M, u≤w → znth ((historyConstruction step hs).result v w) i =
   znth ((historyConstruction step hs).result v u) i := by
   intro w
   induction w using ISigma1.sigma1_succ_induction
   · aesop (config := { terminal := true }) (rule_sets := [Definability])
   case zero =>
     intro hle
     have hz : u=0 := le_antisymm hle (by simp)
     rw [hz]
   case succ w ih =>
     intro hle
     by_cases hprev : u≤w
     · rw [history_old step hs v w i (lt_of_lt_of_le hi hprev), ih hprev]
     · have he : u=w+1 := le_antisymm hle (succ_le_iff_lt.mpr (lt_of_not_ge hprev))
       rw [he]
 exact h w hu

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ModelCourseOfValuesSentences (from ProofSources/ModelCourseOfValuesSentences.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactTransformBranchGraph (from ProofSources/ExactTransformBranchGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

/-- Literal source-transform branch computation, with prior values in an HFS history.
The index graph is supplied explicitly; no recursive result is assumed. -/
def transformBranchGraph (idx : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 7 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.numeral 0)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 2)])) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (idx ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (idx ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 8) :> (![]))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 3)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 4)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 5)]))) (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 10) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 2) :> (![]))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 6)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 7)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 6), (Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 4), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (sourceNodeGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> (![])))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 1)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 2)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 3)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 4)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 5)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 6)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 7)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 6), (Semiterm.numeral 0)])))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma transformBranchGraph_eval (idx : 𝚺ᴬ₁.Semisentence 3)
 (hi : GraphTotalIn (M := M) idx) (z h d n t a b : M) :
 (transformBranchGraph idx).val.Evalb ![z,h,d,n,t,a,b] ↔
 (n=0 ∧ z=0) ∨ (n≠0 ∧ (
 ((t=1 ∨ t=2) ∧ z=modelSourceNode t (graphValue idx hi ![d,a]) (graphValue idx hi ![d,b])) ∨
 ((t=3 ∨ t=4 ∨ t=5) ∧ z=modelSourceNode t (znth h (modelCantor d a)) (znth h (modelCantor d b))) ∨
 ((t=6 ∨ t=7) ∧ b=0 ∧ z=modelSourceNode t (znth h (modelCantor (d+1) a)) 0) ∨
 (¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0)) ∧ z=0))) := by
 simp [transformBranchGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,graphValue_spec idx hi,sourceNodeGraph_eval,
   modelCantor_defined.iff,znth_defined.iff,numeral_eq_natCast]
 simp [sourceNodeGraph,modelCantor_defined.iff,modelSourceNode,numeral_eq_natCast]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp
 by_cases h6 : t=6 <;> by_cases h7 : t=7 <;> simp [h6,h7]

lemma transformBranchGraph_total (idx : 𝚺ᴬ₁.Semisentence 3)
 (hi : GraphTotalIn (M := M) idx) : GraphTotalIn (M := M) (transformBranchGraph idx) := by
 intro v
 have hv : v=![v 0,v 1,v 2,v 3,v 4,v 5] := by
   funext i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => Fin.elim0 i) i
 rw [hv]
 simp only [transformBranchGraph_eval idx hi]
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
/-! unit: ExactSourceDecoderGraphs (from ProofSources/ExactSourceDecoderGraphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def sourceLeftGraph : 𝚺ᴬ₁.Semisentence 2 :=
 compositionGraph unpairLeftGraph (fun _ : Fin 1 => radix8QuotientGraph)
def sourceRightGraph : 𝚺ᴬ₁.Semisentence 2 :=
 compositionGraph unpairRightGraph (fun _ : Fin 1 => radix8QuotientGraph)

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma sourceLeftGraph_total : GraphTotalIn (M := M) sourceLeftGraph :=
 compositionGraph_total _ _ unpairLeftGraph_total (fun _ => radix8QuotientGraph_total)
lemma sourceRightGraph_total : GraphTotalIn (M := M) sourceRightGraph :=
 compositionGraph_total _ _ unpairRightGraph_total (fun _ => radix8QuotientGraph_total)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma sourceLeftGraph_nat (a n : Nat) :
 sourceLeftGraph.val.Evalb ![a,n] ↔ a=(C209Soundness.unpair (n/8)).1 := by
 rw [sourceLeftGraph,compositionGraph_eval]
 constructor
 · rintro ⟨w,ha,hw⟩
   have hw0 : w 0=n/8 := (radix8QuotientGraph_nat _ _).mp (hw 0)
   have hv : w=![w 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
   rw [hv,hw0] at ha
   exact (unpairLeftGraph_nat _ _).mp ha
 · intro h
   refine ⟨![n/8],(unpairLeftGraph_nat _ _).mpr h,?_⟩
   intro i
   have hi : i=0 := Subsingleton.elim _ _; subst i
   exact (radix8QuotientGraph_nat _ _).mpr rfl

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma sourceRightGraph_nat (b n : Nat) :
 sourceRightGraph.val.Evalb ![b,n] ↔ b=(C209Soundness.unpair (n/8)).2 := by
 rw [sourceRightGraph,compositionGraph_eval]
 constructor
 · rintro ⟨w,hb,hw⟩
   have hw0 : w 0=n/8 := (radix8QuotientGraph_nat _ _).mp (hw 0)
   have hv : w=![w 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
   rw [hv,hw0] at hb
   exact (unpairRightGraph_nat _ _).mp hb
 · intro h
   refine ⟨![n/8],(unpairRightGraph_nat _ _).mpr h,?_⟩
   intro i
   have hi : i=0 := Subsingleton.elim _ _; subst i
   exact (radix8QuotientGraph_nat _ _).mpr rfl

end ZFR.ArithmeticRepresentation
end

section
/-! unit: NumericTransform (from ProofSources/NumericTransform.lean) -/
section
namespace ZFR
open C209Soundness

/-- Numeric recursion of sfRenameBody/sfShiftBody/sfSubstBody. Invalid tags and
nonzero quantifier right payloads return zero, exactly as in the MM0 bodies. -/
def sourceTransform (f : Nat → Nat → Nat) (d n : Nat) : Nat :=
 if h : n = 0 then 0 else
 let p := unpair (n/8)
 let t := n%8
 if t=1 then sourceNode 1 (f d p.1) (f d p.2)
 else if t=2 then sourceNode 2 (f d p.1) (f d p.2)
 else if t=3 then sourceNode 3 (sourceTransform f d p.1) (sourceTransform f d p.2)
 else if t=4 then sourceNode 4 (sourceTransform f d p.1) (sourceTransform f d p.2)
 else if t=5 then sourceNode 5 (sourceTransform f d p.1) (sourceTransform f d p.2)
 else if t=6 ∧ p.2=0 then sourceNode 6 (sourceTransform f (d+1) p.1) 0
 else if t=7 ∧ p.2=0 then sourceNode 7 (sourceTransform f (d+1) p.1) 0
 else 0
termination_by n
decreasing_by
 all_goals
   have hq : n/8 < n := Nat.div_lt_self (by omega) (by omega)
   have ha := unpair_left_le (n/8)
   have hb := unpair_right_le (n/8)
   omega

theorem sourceTransform_encode (f : Nat → Nat → Nat)
 (hl : ∀ d, f (d+1) = lift (f d)) (d : Nat) (a : Formula) :
 sourceTransform f d (encodeFormula a) = encodeFormula (rename (f d) a) := by
 induction a generalizing d with
 | bot => rw [encodeFormula, sourceTransform]; rfl
 | mem i j =>
   rw [encodeFormula, sourceTransform]
   simp [sourceNode_ne_zero, sourceNode_tag, sourceNode_payload, sourceUnpair_pair, rename, encodeFormula]
 | eq i j =>
   rw [encodeFormula, sourceTransform]
   simp [sourceNode_ne_zero, sourceNode_tag, sourceNode_payload, sourceUnpair_pair, rename, encodeFormula]
 | and a b ia ib =>
   rw [encodeFormula, sourceTransform]
   simp [sourceNode_ne_zero, sourceNode_tag, sourceNode_payload, sourceUnpair_pair, rename, encodeFormula, ia, ib]
 | or a b ia ib =>
   rw [encodeFormula, sourceTransform]
   simp [sourceNode_ne_zero, sourceNode_tag, sourceNode_payload, sourceUnpair_pair, rename, encodeFormula, ia, ib]
 | imp a b ia ib =>
   rw [encodeFormula, sourceTransform]
   simp [sourceNode_ne_zero, sourceNode_tag, sourceNode_payload, sourceUnpair_pair, rename, encodeFormula, ia, ib]
 | all a ia =>
   rw [encodeFormula, sourceTransform]
   simp [sourceNode_ne_zero, sourceNode_tag, sourceNode_payload, sourceUnpair_pair, rename, encodeFormula, ia, hl]
 | ex a ia =>
   rw [encodeFormula, sourceTransform]
   simp [sourceNode_ne_zero, sourceNode_tag, sourceNode_payload, sourceUnpair_pair, rename, encodeFormula, ia, hl]

def sourceRenameIndex (σ : Nat → Nat) (d i : Nat) := if i < d then i else d + σ (i-d)
def sourceShiftIndex (d i : Nat) := if i < d then i else i+1
def sourceSubstIndex (t d i : Nat) := if i < d then i else if i=d then t+d else i-1

theorem sourceRenameIndex_lift (σ : Nat → Nat) (d : Nat) :
 sourceRenameIndex σ (d+1) = lift (sourceRenameIndex σ d) := by
 funext i; cases i with
 | zero => simp [sourceRenameIndex, lift]
 | succ i =>
   simp only [sourceRenameIndex, lift]
   split <;> split <;> rename_i h h' <;> try omega
   have hs : i+1-(d+1) = i-d := by omega
   rw [hs]; omega

theorem sourceShiftIndex_lift (d : Nat) : sourceShiftIndex (d+1) = lift (sourceShiftIndex d) := by
 funext i; cases i <;> simp only [sourceShiftIndex, lift] <;> split <;> simp_all

theorem sourceSubstIndex_lift (t d : Nat) : sourceSubstIndex t (d+1) = lift (sourceSubstIndex t d) := by
 funext i; cases i with
 | zero => simp [sourceSubstIndex, lift]
 | succ i =>
   simp only [sourceSubstIndex, lift]
   by_cases h : i < d
   · simp [h, show i+1 < d+1 by omega]
   · by_cases he : i = d
     · subst i; simp [Nat.add_assoc]
     · simp [h, he, show ¬i+1 < d+1 by omega, show i+1 ≠ d+1 by omega]
       omega

def sourceRename (σ : Nat → Nat) := sourceTransform (sourceRenameIndex σ)
def sourceShift := sourceTransform sourceShiftIndex
def sourceSubst (d t n : Nat) := sourceTransform (sourceSubstIndex t) d n

theorem sourceRename_encode (σ : Nat → Nat) (a : Formula) :
 sourceRename σ 0 (encodeFormula a) = encodeFormula (rename σ a) := by
 have h := sourceTransform_encode (sourceRenameIndex σ) (sourceRenameIndex_lift σ) 0 a
 have hi : sourceRenameIndex σ 0 = σ := by funext i; simp [sourceRenameIndex]
 simpa only [sourceRename, hi] using h

theorem sourceShift_encode (a : Formula) :
 sourceShift 0 (encodeFormula a) = encodeFormula (shift a) := by
 have h := sourceTransform_encode sourceShiftIndex sourceShiftIndex_lift 0 a
 have hi : sourceShiftIndex 0 = Nat.succ := by funext i; simp [sourceShiftIndex]
 simpa only [sourceShift, hi, shift] using h

theorem sourceSubst_encode (t : Nat) (a : Formula) :
 sourceSubst 0 t (encodeFormula a) = encodeFormula (subst t a) := by
 have hi : sourceSubstIndex t 0 = substMap t := by
   funext i; cases i <;> simp [sourceSubstIndex, substMap]
 have h := sourceTransform_encode (sourceSubstIndex t) (sourceSubstIndex_lift t) 0 a
 simpa [sourceSubst, subst, hi] using h

end ZFR
end

section
/-! unit: ExactIndexEquations (from ProofSources/ExactIndexEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def shiftIndexGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)])])))
def substIndexGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 3), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 3)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 1)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 3)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]), (Semiterm.bvar 3)]))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma shiftIndexGraph_total : GraphTotalIn (M := M) shiftIndexGraph := by
 classical
 intro v
 by_cases h : v 1 < v 0
 · refine ⟨v 1,?_,?_⟩ <;> simp [shiftIndexGraph,h]
 · refine ⟨v 1+1,?_,?_⟩ <;> simp [shiftIndexGraph,h]

lemma substIndexGraph_total : GraphTotalIn (M := M) substIndexGraph := by
 intro v
 rcases lt_trichotomy (v 2) (v 0) with h|h|h
 · refine ⟨v 2,?_,?_⟩ <;> simp [substIndexGraph,h,ne_of_lt h,not_lt_of_gt h]
 · refine ⟨v 1+v 0,?_,?_⟩ <;> simp [substIndexGraph,h]
 · have hi : 0<v 2 := lt_of_le_of_lt (by simp) h
   obtain ⟨j,hj⟩ := eq_succ_of_pos hi
   refine ⟨j,?_,?_⟩
   · have hh : (v 2<v 0 ∧ j=v 2) ∨ (v 2=v 0 ∧ j=v 1+v 0) ∨ (v 0<v 2 ∧ j+1=v 2) :=
       Or.inr (Or.inr ⟨h,hj.symm⟩)
     simpa [substIndexGraph] using hh
   · intro y hy
     have he : y+1=v 2 := by simpa [substIndexGraph,h,not_lt_of_gt h,ne_of_gt h] using hy
     exact add_right_cancel (he.trans hj)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem shiftIndexGraph_exact (y d i : Nat) :
 shiftIndexGraph.val.Evalb ![y,d,i] ↔ y=sourceShiftIndex d i := by
 by_cases h : i<d <;> simp [shiftIndexGraph,sourceShiftIndex,h]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem substIndexGraph_exact (y d t i : Nat) :
 substIndexGraph.val.Evalb ![y,d,t,i] ↔ y=sourceSubstIndex t d i := by
 by_cases h : i<d
 · simp [substIndexGraph,sourceSubstIndex,h,show i≠d by omega,show ¬d<i by omega]
 · by_cases he : i=d
   · simp [substIndexGraph,sourceSubstIndex,h,he]
   · simp [substIndexGraph,sourceSubstIndex,h,he,show d<i by omega]
     omega

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactTransformStepGraph (from ProofSources/ExactTransformStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def transformStepGraph (idx : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 7) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 7) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (radix8ResidueGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceLeftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceRightGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) ((transformBranchGraph idx) ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelTransformStep (idx : 𝚺ᴬ₁.Semisentence 3)
 (hi : GraphTotalIn (M := M) idx) (h i : M) : M :=
 let d := graphValue unpairLeftGraph unpairLeftGraph_total ![i]
 let n := graphValue unpairRightGraph unpairRightGraph_total ![i]
 let t := graphValue radix8ResidueGraph radix8ResidueGraph_total ![n]
 let a := graphValue sourceLeftGraph sourceLeftGraph_total ![n]
 let b := graphValue sourceRightGraph sourceRightGraph_total ![n]
 graphValue (transformBranchGraph idx) (transformBranchGraph_total idx hi) ![h,d,n,t,a,b]

lemma transformStepGraph_eval (idx : 𝚺ᴬ₁.Semisentence 3)
 (hi : GraphTotalIn (M := M) idx) (z h i : M) :
 (transformStepGraph idx).val.Evalb ![z,h,i] ↔ z=modelTransformStep idx hi h i := by
 simp [transformStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,
   graphValue_spec unpairLeftGraph unpairLeftGraph_total,
   graphValue_spec unpairRightGraph unpairRightGraph_total,
   graphValue_spec radix8ResidueGraph radix8ResidueGraph_total,
   graphValue_spec sourceLeftGraph sourceLeftGraph_total,
   graphValue_spec sourceRightGraph sourceRightGraph_total,
   graphValue_spec (transformBranchGraph idx) (transformBranchGraph_total idx hi),modelTransformStep]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]

lemma transformStepGraph_total (idx : 𝚺ᴬ₁.Semisentence 3)
 (hi : GraphTotalIn (M := M) idx) : GraphTotalIn (M := M) (transformStepGraph idx) := by
 intro v
 have hv : v=![v 0,v 1] := by funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun x => Fin.elim0 x) j
 rw [hv]
 simp only [transformStepGraph_eval idx hi]
 exact ⟨_,rfl,fun _ h => h⟩

/-- This explicit graph, unlike a choice of PR representation, has the literal
source branch equations. Correctness of history lookup is established separately. -/
noncomputable def sourceShiftHistory : PR.Construction M (historyBlueprint (transformStepGraph shiftIndexGraph)) :=
 historyConstruction (transformStepGraph shiftIndexGraph) (transformStepGraph_total shiftIndexGraph shiftIndexGraph_total)

end ZFR.ArithmeticRepresentation
end


