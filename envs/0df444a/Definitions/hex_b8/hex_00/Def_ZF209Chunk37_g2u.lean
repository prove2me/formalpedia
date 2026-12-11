-- Prove2me | Definitions.hex_b8.hex_00.Def_ZF209Chunk37_g2u
-- name    : ZF209Chunk37_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:17:22.164138+00:00
-- url     : https://prove2.me/theorems/b800b75d-bce1-5065-8cdb-b7be63174281
-- title:
--   ZF209Chunk37_g2u
-- statement:
--   ZF209Chunk37_g2u is a chunk in the Palomar ZF209 development, the 37 successor importing only the published Def_ZF209Chunk36_g2u module. It develops the exact trace formula for the first-order arithmetic representation, giving bounded universal closure properties for positive Sigma1 relations.

module

public import Definitions.hex_b5.hex_c1.Def_ZF209Chunk36_g2u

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
/-! unit: ExactTraceFormula (from ProofSources/ExactTraceFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma ruleHead_defined : 𝚺ᴬ₁.DefinedFunction₁ (modelListHead (M:=M)) listHeadGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]; exact listHeadGraph_eval _ _)
/-- Bounded universal closure of a positive Sigma1 relation; no truth-indicator. -/
def traceFormula (rel : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 0) :> (![]))))) (Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (rel ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))))
def modelTrace (rel : M → M → Prop) (n : M) : Prop := modelTailIter n n=0 ∧
 ∀ k<n, modelTailIter k n=0 ∨ rel (modelListHead (modelTailIter k n)) (modelListTail (modelTailIter k n))
lemma traceFormula_defined (rel : 𝚺ᴬ₁.Semisentence 2) (R : M → M → Prop) (hR : 𝚺ᴬ₁.DefinedRel R rel) :
 𝚺ᴬ₁.DefinedPred (modelTrace R) (traceFormula rel) := .mk (by
 intro v
 simp [traceFormula,modelTrace,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 tailIterationGraph_defined.iff,ruleHead_defined.iff,ruleTail_defined.iff,hR.iff,eq_comm])
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactTraceNat (from ProofSources/ExactTraceNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
lemma tail_zero_nat : modelListTail (0:Nat)=0 := by rw [modelListTail_nat]; rfl
lemma tailIter_zero_nat (k : Nat) : modelTailIter k (0:Nat)=0 := by
 induction k with
 | zero => exact modelTailIter_zero 0
 | succ k ih => rw [show k+1=k+1 from rfl,modelTailIter_succ,ih,tail_zero_nat]
lemma tailIter_commute_nat (k n : Nat) : modelTailIter k (modelListTail n)=modelTailIter (k+1) n := by
 induction k with
 | zero => rw [modelTailIter_zero,modelTailIter_succ,modelTailIter_zero]
 | succ k ih => rw [modelTailIter_succ,ih,modelTailIter_succ (k+1)]
lemma tailIter_stops_nat (k n : Nat) (h:n≤k) : modelTailIter k n=0 := by
 induction k generalizing n with
 | zero =>
   have hn:n=0 := by omega
   subst n
   exact modelTailIter_zero 0
 | succ k ih =>
   by_cases hn:n=0
   · subst n; exact tailIter_zero_nat _
   · rw [←tailIter_commute_nat]
     apply ih
     have hh:=modelListTail_lt n (by omega : 0<n)
     omega
lemma trace_valid_tail_nat (R : Nat → Nat → Prop) (n : Nat) (h:numericTraceValid R n) :
 numericTraceValid R (modelListTail n) := by
 by_cases hn:n=0
 · subst n; rw [tail_zero_nat]; exact h
 · rw [numericTraceValid] at h
   simp only [hn,↓reduceDIte] at h
   simpa only [modelListTail_nat] using h.1
lemma trace_valid_step_nat (R : Nat → Nat → Prop) (n : Nat) (h:numericTraceValid R n) (hn:n≠0) :
 R (modelListHead n) (modelListTail n) := by
 rw [numericTraceValid] at h
 simp only [hn,↓reduceDIte] at h
 simpa only [modelListHead_nat,modelListTail_nat] using h.2
lemma trace_valid_iter_nat (R : Nat → Nat → Prop) (n : Nat) (h:numericTraceValid R n) (k : Nat) :
 numericTraceValid R (modelTailIter k n) := by
 induction k with
 | zero => simpa only [modelTailIter_zero] using h
 | succ k ih => rw [modelTailIter_succ]; exact trace_valid_tail_nat R _ ih
lemma modelTrace_nat (R : Nat → Nat → Prop) (n : Nat) : modelTrace R n ↔ numericTraceValid R n := by
 constructor
 · intro h
   induction n using Nat.strong_induction_on with
   | h n ih =>
     by_cases hn:n=0
     · subst n; exact numericTraceValid_zero R
     · have hnpos:0<n := by omega
       have htail:modelListTail n<n := modelListTail_lt n hnpos
       have hr := h.2 0 hnpos
       simp only [modelTailIter_zero] at hr
       have hr' := hr.resolve_left hn
       have hv : modelTrace R (modelListTail n) := by
         refine ⟨tailIter_stops_nat _ _ (by rfl),?_⟩
         intro k hk
         have hkn:k+1<n := by omega
         simpa only [tailIter_commute_nat] using h.2 (k+1) hkn
       have hi := ih (modelListTail n) htail hv
       rw [numericTraceValid]
       simp only [hn,↓reduceDIte]
       simpa only [modelListHead_nat,modelListTail_nat] using And.intro hi hr'
 · intro h
   refine ⟨tailIter_stops_nat n n (by rfl),?_⟩
   intro k hk
   by_cases hz:modelTailIter k n=0
   · exact Or.inl hz
   · exact Or.inr (trace_valid_step_nat R _ (trace_valid_iter_nat R n h k) hz)
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactFullTraceFormula (from ProofSources/ExactFullTraceFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma modelFullRules_nat (r xs : Nat) : modelFullRules r xs ↔ sourceFullRules r xs := by
 have hu (p r : Nat) : modelUnary p r ↔ sourceUnary p r := (unaryFormula_eval p r).symm.trans (unaryFormula_nat p r)
 have hb (r : Nat) : modelBase r ↔ sourceBase r := (baseFormula_eval r).symm.trans (baseFormula_nat r)
 have hbi (p q r : Nat) : modelBinary p q r ↔ sourceBinary p q r := (binaryFormula_eval p q r).symm.trans (binaryFormula_nat p q r)
 simp only [modelFullRules,sourceFullRules,hu,hb,hbi,modelMember_nat]
def fullTraceFormula : 𝚺ᴬ₁.Semisentence 1 := traceFormula fullRuleFormula
lemma fullTraceFormula_defined : 𝚺ᴬ₁.DefinedPred (modelTrace (modelFullRules (M:=M))) fullTraceFormula :=
 traceFormula_defined fullRuleFormula modelFullRules fullRuleFormula_defined
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactTailIterationModel (from ProofSources/ExactTailIterationModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
instance modelTailIter_definable : 𝚺ᴬ₁-Function₂ (modelTailIter (M:=M)) := tailIterationGraph_defined.to_definable
instance modelListTail_definable : 𝚺ᴬ₁-Function₁ (modelListTail (M:=M)) := ruleTail_defined.to_definable
lemma modelListTail_zero : modelListTail (0:M)=0 := by
 have hp : modelPredecessor (0:M)=0 := by
  symm
  apply (predecessorGraph_value _ _).mp
  exact (predecessorGraph_eval _ _).mpr (Or.inl ⟨rfl,rfl⟩)
 rw [modelListTail,hp,←modelCantor_zero,modelUnpairRight_pair]
 exact modelCantor_zero.symm

lemma modelTailIter_at_zero (k : M) : modelTailIter k (0:M)=0 := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => exact modelTailIter_zero 0
 case succ k ih => rw [modelTailIter_succ,ih,modelListTail_zero]
lemma modelTailIter_commute (k n : M) : modelTailIter k (modelListTail n)=modelTailIter (k+1) n := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => rw [modelTailIter_zero,modelTailIter_succ,modelTailIter_zero]
 case succ k ih => rw [modelTailIter_succ,ih,modelTailIter_succ (k+1)]
lemma modelTailIter_stops (k n : M) (hn:n≤k) : modelTailIter k n=0 := by
 have hh : ∀k : M, ∀n≤k, modelTailIter k n=0 := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
   intro n hn
   have hz:n=0 := le_antisymm hn (by simp)
   rw [hz,modelTailIter_zero]
  case succ k ih =>
   intro n hn
   by_cases hz:n=0
   · rw [hz,modelTailIter_at_zero]
   · rw [←modelTailIter_commute]
     apply ih
     have hlt := modelListTail_lt n (pos_iff_ne_zero.mpr hz)
     exact lt_succ_iff_le.mp (lt_of_lt_of_le hlt hn)
 exact hh k n hn
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactTraceModelEquations (from ProofSources/ExactTraceModelEquations.lean) -/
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
/-! unit: ModelPredicateOrderInduction (from ProofSources/ModelPredicateOrderInduction.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano.FormulaCertificate
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {e : Nat → M} {P Q : (Fin 1 → M) → Prop}
def iffCert (a : FormulaCertificate e 1 P) (b : FormulaCertificate e 1 Q) :
 FormulaCertificate e 1 (fun v => P v ↔ Q v) where
 formula := (a.formula 🡒 b.formula) ⋏ (b.formula 🡒 a.formula)
 correct := by intro v; simp [←a.correct,←b.correct,iff_iff_implies_and_implies]
def orderBoundedAll (a : FormulaCertificate e 1 P) :
 FormulaCertificate e 1 (fun v => ∀y<v 0,P ![y]) where
 formula := ∀¹ (((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) : ArithmeticSemiformula Nat 2) 🡒
   (Rew.bind (L:=ℒₒᵣ) ![#0] Semiterm.fvar ▹ a.formula))
 correct := by
  intro v
  simp [Semiformula.eval_rew,Function.comp_def]
  have hv (y:M) : (fun _ : Fin 1=>y)=![y] := by
   funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
  simp only [hv,←a.correct]
theorem orderInduction (a : FormulaCertificate e 1 P)
 (step : ∀x,(∀y<x,P ![y]) → P ![x]) : ∀x,P ![x] := by
 have h := a.orderBoundedAll.induction
 have h0 : ∀y<(0:M),P ![y] := by intro y hy; exact False.elim (not_lt_zero hy)
 have hs : ∀x : M,(∀y<x,P ![y]) → ∀y<x+1,P ![y] := by
  intro x hx y hy
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hy) with h|h
  · exact hx y h
  · subst y; exact step x hx
 intro x
 exact h h0 hs (x+1) x (lt_add_one x)
def fromSemisentence (e : Nat → M) (φ : ArithmeticSemisentence 1) :
 FormulaCertificate e 1 (fun v => φ.Evalb v) where
 formula := Rew.rewriteMap (L:=ℒₒᵣ) (Empty.elim : Empty → Nat) ▹ φ
 correct := by intro v; simp [Semiformula.eval_rewriteMap,Function.comp_def,Empty.eq_elim]
end ZF209.MM0ModelPeano.FormulaCertificate
end

section
/-! unit: ModelSourcePredicateUniqueness (from ProofSources/ModelSourcePredicateUniqueness.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Explicit model recurrences, to be discharged by the actual MM0 interpretation. -/
structure SourceWfPredicateRecurrences (P : M → Prop) : Prop where
 zero : P 0
 node : ∀t a b,t<8 → 0<modelSourceNode t a b →
  (P (modelSourceNode t a b) ↔ (t=1 ∨ t=2) ∨
   ((t=3 ∨ t=4 ∨ t=5) ∧ P a ∧ P b) ∨ ((t=6 ∨ t=7) ∧ b=0 ∧ P a))
def certificateOfDefinedPred (e : Nat → M) (φ : 𝚺ᴬ₁.Semisentence 1) (Q : M → Prop)
 (hQ : 𝚺ᴬ₁.DefinedPred Q φ) : FormulaCertificate e 1 (fun v=>Q (v 0)) := {
 formula := (FormulaCertificate.fromSemisentence e φ.val).formula
 correct := fun v => hQ.iff.symm.trans ((FormulaCertificate.fromSemisentence e φ.val).correct v) }
/-- Genuine PA order induction on explicit formalism; not external well-foundedness. -/
theorem sourceWfPredicate_unique (P : M → Prop) (e : Nat → M)
 (cert : FormulaCertificate e 1 (fun v=>P (v 0)))
 (hr : SourceWfPredicateRecurrences P) : ∀n,P n ↔ modelSourceWf n := by
 let q := certificateOfDefinedPred e sourceWfFormula modelSourceWf sourceWfFormula_defined
 have c := cert.iffCert q
 apply c.orderInduction
 intro n ih
 change P n ↔ modelSourceWf n
 change ∀y<n,P y ↔ modelSourceWf y at ih
 by_cases hz:n=0
 · subst n; exact iff_of_true hr.zero modelSourceWf_zero
 · obtain ⟨t,a,b,ht,he⟩ := modelSourceNode_surjective n
   have hp : 0<modelSourceNode t a b := he ▸ pos_iff_ne_zero.mpr hz
   have ha : a<n := he ▸ modelSourceNode_left_lt t a b hp
   have hb : b<n := he ▸ modelSourceNode_right_lt t a b hp
   rw [he,hr.node t a b ht hp,modelSourceWf_node t a b ht hp,ih a ha,ih b hb]
structure ContextWfPredicateRecurrences (P : M → Prop) : Prop where
 zero : P 0
 cons : ∀a b,P (modelListCons a b) ↔ modelSourceWf a ∧ P b
structure TracePredicateRecurrences (R : M → M → Prop) (P : M → Prop) : Prop where
 zero : P 0
 cons : ∀a b,P (modelListCons a b) ↔ P b ∧ R a b
theorem tracePredicate_unique (R : M → M → Prop) (rel : 𝚺ᴬ₁.Semisentence 2)
 (hR : 𝚺ᴬ₁.DefinedRel R rel) (P : M → Prop) (e : Nat → M)
 (cert : FormulaCertificate e 1 (fun v=>P (v 0))) (hr : TracePredicateRecurrences R P) :
 ∀n,P n ↔ modelTrace R n := by
 let q := certificateOfDefinedPred e (traceFormula rel) (modelTrace R) (traceFormula_defined rel R hR)
 apply (cert.iffCert q).orderInduction
 intro n ih
 change P n ↔ modelTrace R n
 by_cases hz:n=0
 · subst n; exact iff_of_true hr.zero (modelTrace_zero R)
 · have hp:0<n := pos_iff_ne_zero.mpr hz
   have he:n=modelListCons (modelListHead n) (modelListTail n) := (modelList_reconstruct n hp).symm
   have ht := modelListTail_lt n hp
   rw [he,hr.cons,modelTrace_cons]
   exact and_congr (ih (modelListTail n) ht) Iff.rfl
end ZFR.ArithmeticRepresentation
end

section
/-! unit: LiteralMemberModelAlignment (from ProofSources/LiteralMemberModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def memberFixFirst (e : Nat → M) (P : M → M → Prop)
 (c : FormulaCertificate e 2 (fun v=>P (v 0) (v 1))) :
 FormulaCertificate e 1 (fun v=>P (e 0) (v 0)) where
 formula := (c.formula ⇜ ((Semiterm.fvar 0) :> ((Semiterm.bvar 0) :> (![]))))
 correct := by
  intro v
  have hv : (fun _ : Fin 1=>v 0)=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
  simpa [hv,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq] using c.correct ![e 0,v 0]
lemma literalMember_modelMember (a g : M) : t144 a g ↔ modelMember a g := by
 let e : Nat → M := fun _=>a
 let c := literalContextMembership_certificate e
 let p := memberFixFirst e (fun x y=>t144 x y) c
 let q : FormulaCertificate e 1 (fun v=>modelMember a (v 0)) := {
  formula := (memberFormula ⇜ ((Semiterm.fvar 0) :> ((Semiterm.bvar 0) :> (![]))))
  correct := by
   intro v
   have hv : (fun _ : Fin 1=>v 0)=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
   simpa [hv,Semiformula.eval_rew,Function.comp_def,e,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq] using (memberFormula_eval a (v 0)).symm }
 have all := (p.iffCert q).orderInduction (by
  intro n ih
  change t144 a n ↔ modelMember a n
  change ∀y<n,t144 a y ↔ modelMember a y at ih
  by_cases hz:n=0
  · subst n
    have hn : ¬t144 a 0 := by simpa [t1,t28] using p2375 (M:=M) a
    simp only [hn, modelMember, modelMemberCode_zero, zero_ne_one, iff_self]
  · have hp:0<n := pos_iff_ne_zero.mpr hz
    have he:n=modelListCons (modelListHead n) (modelListTail n) := (modelList_reconstruct n hp).symm
    have ht:=modelListTail_lt n hp
    have hc : t144 a (modelListCons (modelListHead n) (modelListTail n)) ↔
      a=modelListHead n ∨ t144 a (modelListTail n) := by
      simpa [t3,t2,t0,t1,t4,t10,literalCons_modelListCons,or_iff_not_imp_left,iff_iff_implies_and_implies] using p2376 (M:=M) a (modelListHead n) (modelListTail n)
    rw [he,hc,modelMember_cons,ih (modelListTail n) ht]
    rw [eq_comm])
 exact all g
end ZF209.MM0ModelReplay
end

section
/-! unit: ExactFixedAxiomClosed (from ProofSources/ExactFixedAxiomClosed.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma modelFixedFormula_bound (f : Formula) (n : Nat) (hf : Bound f n) :
 modelSourceBound (n:M) (modelFixedFormula f) := by
 induction f generalizing n with
 | bot => exact modelSourceBound_zero _
 | mem i j =>
  apply (modelSourceBound_atomic _ _ _ _ (Or.inl rfl)).mpr
  exact ⟨model_natCast_lt hf.1,model_natCast_lt hf.2⟩
 | eq i j =>
  apply (modelSourceBound_atomic _ _ _ _ (Or.inr rfl)).mpr
  exact ⟨model_natCast_lt hf.1,model_natCast_lt hf.2⟩
 | and a b ia ib =>
  apply (modelSourceBound_binary _ _ _ _ (Or.inl rfl)).mpr
  exact ⟨ia n hf.1,ib n hf.2⟩
 | or a b ia ib =>
  apply (modelSourceBound_binary _ _ _ _ (Or.inr (Or.inl rfl))).mpr
  exact ⟨ia n hf.1,ib n hf.2⟩
 | imp a b ia ib =>
  apply (modelSourceBound_binary _ _ _ _ (Or.inr (Or.inr rfl))).mpr
  exact ⟨ia n hf.1,ib n hf.2⟩
 | all a ia =>
  apply (modelSourceBound_binder _ _ _ (Or.inl rfl)).mpr
  simpa using ia (n+1) hf
 | ex a ia =>
  apply (modelSourceBound_binder _ _ _ (Or.inr rfl)).mpr
  simpa using ia (n+1) hf
lemma fixedAxiomList_closed (f : Formula) (hf : f∈fixedAxiomList) : Bound f 0 := by
 have hx : sourceZfrFixed (encodeFormula f) := by
  apply (fixedAxiomFormula_nat _).mp
  apply (fixedFormulaListGraph_eval _ _).mpr
  exact ⟨f,hf,(modelFixedFormula_nat f).symm⟩
 exact (sourceBound_encode f 0).mp (sourceZfrFixed_closed hx)
lemma modelFixedAxiom_closed (z : M) (hz : modelFixedAxiom z) : modelSourceBound 0 z := by
 obtain ⟨f,hf,rfl⟩ := hz
 exact modelFixedFormula_bound f 0 (fixedAxiomList_closed f hf)
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactMemberBound (from ProofSources/ExactMemberBound.lean) -/
section
namespace ZFR.ArithmeticRepresentation
lemma modelMember_lt_nat (a n : Nat) (hm : modelMember a n) : a<n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  by_cases hn:n=0
  · subst n; simp [modelMember,modelMemberCode_zero] at hm
  let x := (C209Soundness.unpair (n-1)).1
  let t := (C209Soundness.unpair (n-1)).2
  have ht:t<n := by have h:=C209Soundness.unpair_right_le (n-1); dsimp [t]; omega
  have hx:x<n := by have h:=C209Soundness.unpair_left_le (n-1); dsimp [x]; omega
  have he:n=modelListCons x t := by
   rw [modelListCons,modelCantor_nat]
   dsimp [x,t]; rw [C209Soundness.unpair_spec]; omega
  rw [he,modelMember_cons] at hm
  rcases hm with ha|ha
  · omega
  · exact Nat.lt_trans (ih t ht ha) ht
end ZFR.ArithmeticRepresentation
end


