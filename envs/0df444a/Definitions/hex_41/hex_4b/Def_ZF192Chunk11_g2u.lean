-- Prove2me | Definitions.hex_41.hex_4b.Def_ZF192Chunk11_g2u
-- name    : ZF192Chunk11_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:28:46.845657+00:00
-- url     : https://prove2.me/theorems/414b3b8e-6776-5b43-a40b-61aa0480798d
-- title:
--   ZF192Chunk11_g2u
-- statement:
--   ZF192Chunk11_g2u is chunk 11 of the ZF192 definition chain in the Palomar ZF192 development, importing the published server module Def_ZF192Chunk10_g2u. It carries the coding/history/course-of-values/list/member/calculus-codes units preserved verbatim from the keeper body modulo ONLY (a) L3 import repoint Def_ZF192Chunk10 -> Def_ZF192Chunk10_g2u and (b) 5 seqCons notation rewrites per Chunk09_g2u precedent. Formalization Note: Definitions-chunk submission; predecessor Def_ZF192Chunk10_g2u SERVER (PUBLISHED run484 2nd poll, job b3f92c28, tid 4403d2a9, server sha 6039838b); FULL expanded guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix-reg/prelude/native_decide/sorry/admit/maxHeartbeats absent); keeper metadata STAGED-VALIDATED-PRESTAGE publishable with own EXIT0 2.3s; gate484 own olean-deleted rebuild EXIT0 Built 2.1s WALL 2.71s <=120s pinned v4.33.1 shared-cache zf192 sandbox, FULL64 recomputed fresh == keeper metadata.

module

public import Definitions.hex_44.hex_03.Def_ZF192Chunk10_g2u
public import Std

set_option autoImplicit false
@[expose] public section

section
/-! unit: ZF192Support.Coding.Histories.TraceEquations (from ZF192Support/Coding/Histories/TraceEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma modelTrace_zero (R : M → M → Prop) : modelTrace R 0 := by
 refine ⟨modelTailIter_zero 0,?_⟩
 intro k hk; exact False.elim (not_lt_zero hk)
lemma modelTrace_cons (R : M → M → Prop) (a b : M) : modelTrace R (modelListCons a b) ↔ modelTrace R b ∧ R a b := by
 let n := modelListCons a b
 have hn : 0<n := by dsimp [n,modelListCons]; simp
 have hb : b<n := by simpa only [n,modelListTail_cons] using modelListTail_lt n hn
 constructor
 · intro h
   have hr := h.2 0 hn
   simp only [modelTailIter_zero] at hr
   have hr' := hr.resolve_left (ne_of_gt hn)
   have hv : modelTrace R b := by
    refine ⟨modelTailIter_stops b b le_rfl,?_⟩
    intro k hk
    have hkn : k+1<n := lt_of_le_of_lt (succ_le_iff_lt.mpr hk) hb
    have he := h.2 (k+1) hkn
    rw [←modelTailIter_commute,show modelListTail n=b from modelListTail_cons a b] at he
    exact he
   exact ⟨hv,by simpa only [n,modelListHead_cons,modelListTail_cons] using hr'⟩
 · rintro ⟨h,hr⟩
   refine ⟨modelTailIter_stops n n le_rfl,?_⟩
   intro k hk
   by_cases hz:k=0
   · subst k
     right
     simpa only [modelTailIter_zero,n,modelListHead_cons,modelListTail_cons] using hr
   · obtain ⟨l,hl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr hz)
     rw [hl,←modelTailIter_commute,show modelListTail n=b from modelListTail_cons a b]
     by_cases hlb:l<b
     · exact h.2 l hlb
     · exact Or.inl (modelTailIter_stops l b (le_of_not_gt hlb))
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Arithmetic.CourseOfValues (from ZF192Support/Coding/Arithmetic/CourseOfValues.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Bounding.HierarchySymbol
namespace ZFR.ArithmeticRepresentation

def historyBlueprint {k} (step : 𝚺ᴬ₁.Semisentence (k+3)) : PR.Blueprint k where
 zero := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])
 succ := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((step ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 4)))))) ((seqConsDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> ![])))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def historyConstruction {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) : PR.Construction M (historyBlueprint step) where
 zero := fun _ => 0
 succ := fun v i h => seqCons h (graphValue step hs (h :> i :> v))
 zero_defined := .mk (by intro v; simp [historyBlueprint])
 succ_defined := .mk (by
   intro v
   simp [historyBlueprint,Semiformula.eval_rew,Empty.eq_elim,Function.comp_def,
     Matrix.comp_vecCons',seqCons_defined.iff]
   change (∃ x, step.val.Evalb (x :> v 1 :> v 2 :> fun i => v i.succ.succ.succ) ∧ _) ↔ _
   simp only [graphValue_spec step hs]
   simp)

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

lemma history_seq_length {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) (u : M) :
 Seq ((historyConstruction step hs).result v u) ∧ lh ((historyConstruction step hs).result v u)=u := by
 let c := historyConstruction step hs
 induction u using ISigma1.sigma1_succ_induction
 · have hf := history_result_definable step hs v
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
   change Seq (seqCons (c.result v u) _) ∧ lh (seqCons (c.result v u) _)=u+1
   exact ⟨ih.1.seqCons _,by rw [ih.1.lh_seqCons,ih.2]⟩

lemma history_last {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) (u : M) :
 znth ((historyConstruction step hs).result v (u+1)) u =
 graphValue step hs ((historyConstruction step hs).result v u :> u :> v) := by
 let c := historyConstruction step hs
 have ih := history_seq_length step hs v u
 rw [PR.Construction.result_succ]
 change znth (seqCons (c.result v u) _) u=_
 apply (ih.1.seqCons _).znth_eq_of_mem
 have hlen : lh (c.result v u) = u := ih.2
 simpa only [hlen] using lh_mem_seqCons (c.result v u) _

lemma history_old {k} (step : 𝚺ᴬ₁.Semisentence (k+3))
 (hs : GraphTotalIn (M := M) step) (v : Fin k → M) (u i : M) (hi : i<u) :
 znth ((historyConstruction step hs).result v (u+1)) i =
 znth ((historyConstruction step hs).result v u) i := by
 let c := historyConstruction step hs
 have ih := history_seq_length step hs v u
 have hlen : lh (c.result v u) = u := ih.2
 have hm := ih.1.znth (hlen.symm ▸ hi)
 rw [PR.Construction.result_succ]
 change znth (seqCons (c.result v u) _) i=_
 apply (ih.1.seqCons _).znth_eq_of_mem
 exact Seq.subset_seqCons _ _ hm

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Arithmetic.CourseOfValuesEquations (from ZF192Support/Coding/Arithmetic/CourseOfValuesEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Bounding.HierarchySymbol
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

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
   · aesop (config := { terminal := true })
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
/-! unit: ZF192Support.Coding.Arithmetic.CourseOfValuesSentences (from ZF192Support/Coding/Arithmetic/CourseOfValuesSentences.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Lists.MemberStepGraph (from ZF192Support/Coding/Lists/MemberStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def memberStepGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 2, Semiterm.numeral 0])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 2, Semiterm.numeral 0]))) ((∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((listHeadGraph ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 5 :> ![])))) ((listTailGraph ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 5 :> ![])))))) ((znthDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> ![]))))))) ((@HVee.hVee _ _ _ Vee.instHVee ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 2, Semiterm.bvar 6])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 1])))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.numeral 1])))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 2, Semiterm.bvar 6]))) ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 1]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.numeral 0]))))))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma memberStepGraph_eval (z h n x : M) : memberStepGraph.val.Evalb ![z,h,n,x] ↔
 (n=0 ∧ z=0) ∨ (n≠0 ∧
 (((modelListHead n=x ∨ znth h (modelListTail n)=1) ∧ z=1) ∨
 ((modelListHead n≠x ∧ znth h (modelListTail n)≠1) ∧ z=0))) := by
 simp [memberStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,znth_defined.iff]
 simp only [Matrix.constant_eq_singleton]
 simp [listHeadGraph_eval,listTailGraph_eval]

lemma memberStepGraph_total : GraphTotalIn (M := M) memberStepGraph := by
 classical
 intro v
 rw [Matrix.fun_eq_vec_three v]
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
/-! unit: ZF192Support.Coding.Lists.MemberCodeGraph (from ZF192Support/Coding/Lists/MemberCodeGraph.lean) -/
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
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (((historyBlueprint memberStepGraph).resultDef ⇜ (Semiterm.bvar 0 :> ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 3, Semiterm.numeral 1]) :> (Semiterm.bvar 2 :> ![]))))) ((znthDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))))))

lemma memberCodeGraph_eval (z x n : M) : memberCodeGraph.val.Evalb ![z,x,n] ↔ z=modelMemberCode x n := by
 let c := memberHistory (M := M)
 simp [memberCodeGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,c.result_defined_iff,znth_defined.iff]
 simp only [Matrix.constant_eq_singleton]
 change z=znth (c.result ![x] (n+1)) n ↔ z=modelMemberCode x n
 rfl

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Lists.MemberPredicate (from ZF192Support/Coding/Lists/MemberPredicate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

/-- Prove substitution semantics before instantiating the large concrete graph. -/
def memberOutputOne (φ : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (φ ⇜ (Semiterm.numeral 1 :> (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![]))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
omit [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma memberOutputOne_eval (φ : 𝚺ᴬ₁.Semisentence 3) (x n : M) :
 (memberOutputOne φ).val.Evalb ![x,n] ↔ φ.val.Evalb ![1,x,n] := by
 simp [memberOutputOne,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq]
 rw [Matrix.constant_eq_singleton]

def memberFormula : 𝚺ᴬ₁.Semisentence 2 := memberOutputOne memberCodeGraph

lemma memberFormula_eval (x n : M) : memberFormula.val.Evalb ![x,n] ↔ modelMember x n := by
 change (memberOutputOne memberCodeGraph).val.Evalb ![x,n] ↔ modelMemberCode x n=1
 rw [memberOutputOne_eval,memberCodeGraph_eval]
 exact eq_comm

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Lists.MemberDefinability (from ZF192Support/Coding/Lists/MemberDefinability.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma memberCodeGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelMemberCode (M := M)) memberCodeGraph := .mk (by
 intro v
 rw [Matrix.fun_eq_vec_three v]
 exact memberCodeGraph_eval _ _ _)

lemma memberFormula_defined : 𝚺ᴬ₁.DefinedRel (modelMember (M := M)) memberFormula := .mk (by
 intro v
 rw [Matrix.fun_eq_vec_two v]
 exact memberFormula_eval _ _)

instance modelMember_definable : 𝚺ᴬ₁-Relation (modelMember (M := M)) :=
 memberFormula_defined.to_definable

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Calculus.Codes.Basic (from ZF192Support/Calculus/Codes/Basic.lean) -/
section
namespace CCodeSoundness
universe u
variable {α : Type u}
abbrev Assignment (α : Type u) := Nat → α
def update (s : Assignment α) (i : Nat) (x : α) : Assignment α :=
  fun j => if j = i then x else s j

theorem update_same (s : Assignment α) (i : Nat) (x y : α) :
    update (update s i x) i y = update s i y := by
  funext j
  by_cases h : j = i <;> simp [update, h]

theorem update_restore (s : Assignment α) (i : Nat) : update s i (s i) = s := by
  funext j
  by_cases h : j = i
  · subst j; simp [update]
  · simp [update, h]

theorem update_commute (s : Assignment α) (i j : Nat) (h : i ≠ j) (x y : α) :
    update (update s i x) j y = update (update s j y) i x := by
  funext k
  by_cases hi : k = i
  · subst k; simp [update, h]
  · by_cases hj : k = j
    · subst k; simp [update, hi]
    · simp [update, hi, hj]

def All (i : Nat) (P : Assignment α → Prop) (s : Assignment α) : Prop :=
  ∀ x, P (update s i x)

theorem head1_sound (i : Nat) (P Q : Assignment α → Prop) (s : Assignment α) :
    All i P s → All i (fun t => P t → Q t) s → All i Q s := by
  intro hp hpq x
  exact hpq x (hp x)

theorem head2_sound (d h : Nat) (s : Assignment α) :
    ¬ All d (fun t => ¬ t h = t d) s := by
  intro hn
  apply hn (s h)
  by_cases hd : h = d
  · subst h; rfl
  · simp [update, hd]

theorem head3_sound (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    s h = s d → mem (s a) (s h) → mem (s a) (s d) := by
  intro he hm
  exact he ▸ hm

theorem head4_sound (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    mem (s h) (s d) → s h = s a → mem (s a) (s d) := by
  intro hm he
  exact he ▸ hm

theorem head5_sound (a d : Nat) (P : Assignment α → Prop) (s : Assignment α) :
    All d (All a P) s → All a (All d P) s := by
  intro hp
  by_cases h : a = d
  · subst a; exact hp
  · intro x y
    have hh := hp y x
    rw [update_commute s d a (Ne.symm h) y x] at hh
    exact hh

theorem head6_sound (d : Nat) (P : Assignment α → Prop) (s : Assignment α) :
    (¬ All d (fun t => ¬ All d P t) s) → P s := by
  intro hn
  apply Classical.byContradiction
  intro hp
  apply hn
  intro x hall
  have h := hall (s d)
  rw [update_same, update_restore] at h
  exact hp h

theorem rho8_sound (A D H U : Prop) :
    ((H → U) → D) → (D → H) → A → H := by
  intro h hd _
  apply Classical.byContradiction
  intro hn
  have hu : H → U := fun hH => False.elim (hn hH)
  exact hn (hd (h hu))

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Codes.Encoding (from ZF192Support/Calculus/Codes/Encoding.lean) -/
section
namespace CCodeSoundness

inductive Formula where
  | truth : Formula
  | imp : Formula → Formula → Formula
  | mem : Nat → Nat → Formula
  | all : Nat → Formula → Formula
  | eq : Nat → Nat → Formula

def Formula.code : Formula → Nat
  | .truth => 0
  | .imp p q => 4 * cantor p.code q.code
  | .mem i j => 4 * cantor i j + 1
  | .all i p => 4 * cantor p.code i + 2
  | .eq i j => 4 * cantor i j + 3

def Formula.LabelsLT : Formula → Nat → Prop
  | .truth, _ => True
  | .imp p q, n => p.LabelsLT n ∧ q.LabelsLT n
  | .mem i j, n => i < n ∧ j < n
  | .all i p, n => i < n ∧ p.LabelsLT n
  | .eq i j, n => i < n ∧ j < n

theorem Formula.labels_mono (p : Formula) {n m : Nat} (h : n ≤ m)
    (hp : p.LabelsLT n) : p.LabelsLT m := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq => exact ⟨ihp hp.1, ihq hp.2⟩
  | mem i j => exact ⟨Nat.lt_of_lt_of_le hp.1 h, Nat.lt_of_lt_of_le hp.2 h⟩
  | all i p ih => exact ⟨Nat.lt_of_lt_of_le hp.1 h, ih hp.2⟩
  | eq i j => exact ⟨Nat.lt_of_lt_of_le hp.1 h, Nat.lt_of_lt_of_le hp.2 h⟩

theorem Formula.labels_below_code (p : Formula) : p.LabelsLT p.code := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq =>
      have hp := cantor_ge_left p.code q.code
      have hq := cantor_ge_right p.code q.code
      exact ⟨p.labels_mono (by simp only [Formula.code]; omega) ihp,
        q.labels_mono (by simp only [Formula.code]; omega) ihq⟩
  | mem i j =>
      have hi := cantor_ge_left i j
      have hj := cantor_ge_right i j
      simp only [Formula.LabelsLT, Formula.code]
      omega
  | all i p ih =>
      have hi := cantor_ge_right p.code i
      have hp := cantor_ge_left p.code i
      exact ⟨by simp only [Formula.code]; omega,
        p.labels_mono (by simp only [Formula.code]; omega) ih⟩
  | eq i j =>
      have hi := cantor_ge_left i j
      have hj := cantor_ge_right i j
      simp only [Formula.LabelsLT, Formula.code]
      omega

def Formula.Fresh : Formula → Nat → Prop
  | .truth, _ => True
  | .imp p q, x => p.Fresh x ∧ q.Fresh x
  | .mem i j, x => i ≠ x ∧ j ≠ x
  | .all i p, x => i ≠ x ∧ p.Fresh x
  | .eq i j, x => i ≠ x ∧ j ≠ x

theorem Formula.labels_fresh (p : Formula) (x : Nat) (h : p.LabelsLT x) : p.Fresh x := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | mem i j => exact ⟨Nat.ne_of_lt h.1, Nat.ne_of_lt h.2⟩
  | all i p ih => exact ⟨Nat.ne_of_lt h.1, ih h.2⟩
  | eq i j => exact ⟨Nat.ne_of_lt h.1, Nat.ne_of_lt h.2⟩

theorem Formula.self_fresh (p : Formula) : p.Fresh p.code :=
  p.labels_fresh p.code p.labels_below_code

universe u
variable {α : Type u}
def Formula.eval (mem : α → α → Prop) : Formula → Assignment α → Prop
  | .truth, _ => True
  | .imp p q, s => p.eval mem s → q.eval mem s
  | .mem i j, s => mem (s i) (s j)
  | .all i p, s => ∀ v, p.eval mem (update s i v)
  | .eq i j, s => s i = s j

theorem Formula.eval_fresh (p : Formula) (x : Nat) (hf : p.Fresh x)
    (mem : α → α → Prop) (s : Assignment α) (v : α) :
    p.eval mem (update s x v) ↔ p.eval mem s := by
  induction p generalizing s with
  | truth => exact Iff.rfl
  | imp p q ihp ihq =>
      simp only [Formula.eval]
      rw [ihp hf.1 s, ihq hf.2 s]
  | mem i j => simp only [Formula.eval, update, if_neg hf.1, if_neg hf.2]
  | eq i j => simp only [Formula.eval, update, if_neg hf.1, if_neg hf.2]
  | all i p ih =>
      constructor
      · intro h a
        have ha := h a
        rw [update_commute s x i (Ne.symm hf.1) v a] at ha
        exact (ih hf.2 (update s i a)).mp ha
      · intro h a
        rw [update_commute s x i (Ne.symm hf.1) v a]
        exact (ih hf.2 (update s i a)).mpr (h a)

theorem Formula.eval_self_independent (p : Formula) (mem : α → α → Prop)
    (s : Assignment α) (v : α) :
    p.eval mem (update s p.code v) ↔ p.eval mem s :=
  p.eval_fresh p.code p.self_fresh mem s v

end CCodeSoundness
end


