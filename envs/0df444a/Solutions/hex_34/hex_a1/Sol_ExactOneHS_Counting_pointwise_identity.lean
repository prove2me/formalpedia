-- Prove2me | solution 1 for ExactOneHS.Counting.pointwise_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:49:03.295694+00:00
-- url     : https://prove2.me/submissions/fc466041-fa4a-4dc4-b327-ef2ecafc15eb

import Mathlib
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_73.hex_e9.Def_ExactOneHS_Counting_DNFCondition
import Definitions.hex_07.hex_26.Def_ExactOneHS_Counting_PathQuery

namespace ExactOneHSPointwise

open ExactOneHS.Counting OAI.Algorithms.SubexponentialSAT

variable {V : Type} [DecidableEq V]

def val (w : SAT.Assignment V) : Bool ⊕ SAT.Literal V → Bool
  | .inl b => b
  | .inr l => l.eval w

lemma eval_union (w : SAT.Assignment V) (C D : SAT.Clause V) :
    SAT.Clause.eval w (C ∪ D) = (SAT.Clause.eval w C || SAT.Clause.eval w D) := by
  unfold SAT.Clause.eval
  by_cases h1 : ∃ l ∈ C, l.eval w = true <;> by_cases h2 : ∃ l ∈ D, l.eval w = true <;>
    simp_all [Finset.mem_union, or_and_right, exists_or]

lemma eval_endpoint (w : SAT.Assignment V) (a : Bool ⊕ SAT.Literal V) (ha : a ≠ .inl true) :
    SAT.Clause.eval w (endpointLits a) = val w a := by
  rcases a with b | l
  · cases b
    · simp [endpointLits, SAT.Clause.eval, val]
    · exact absurd rfl ha
  · simp [endpointLits, SAT.Clause.eval, val]

lemma eval_taut (w : SAT.Assignment V) (C : SAT.Clause V) (h : isTautological C = true) :
    SAT.Clause.eval w C = true := by
  unfold isTautological at h
  obtain ⟨l, hl, hl'⟩ := of_decide_eq_true h
  unfold SAT.Clause.eval
  apply decide_eq_true
  by_cases hv : l.eval w = true
  · exact ⟨l, hl, hv⟩
  · refine ⟨_, hl', ?_⟩
    simp only [SAT.Literal.eval] at hv ⊢
    cases hw : w l.variable <;> cases hp : l.positive <;> simp_all

lemma subst_sem (w : SAT.Assignment V) (base : SAT.Clause V) (a b : Bool ⊕ SAT.Literal V) :
    (∀ C ∈ (substClause base a b).toFinset, SAT.Clause.eval w C = true) ↔
      (SAT.Clause.eval w base || val w a || val w b) = true := by
  unfold substClause
  split_ifs with h1 h2
  · simp only [Option.toFinset_none, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      true_iff]
    rcases h1 with rfl | rfl <;> simp [val]
  · push Not at h1
    simp only [Option.toFinset_none, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      true_iff]
    have := eval_taut w _ h2
    rwa [eval_union, eval_union, eval_endpoint w a h1.1, eval_endpoint w b h1.2] at this
  · push Not at h1
    simp only [Option.toFinset_some, Finset.mem_singleton, forall_eq]
    rw [eval_union, eval_union, eval_endpoint w a h1.1, eval_endpoint w b h1.2]

variable (P : TwoBoundaryInput)

/-- path node values: `z_0 = 0`, internal `z`, `z_h = β` -/
def yv (β : Bool) (z : Fin (P.h - 1) → Bool) (k : ℕ) : Bool :=
  if h0 : k = 0 then false else if hk : k < P.h then z ⟨k - 1, by omega⟩ else β

lemma node_val (β : Bool) (x : Fin P.n → Bool) (z : Fin (P.h - 1) → Bool) (k : ℕ) (pos : Bool) :
    val (Fin.append x z) (P.nodeLit β k pos) = (yv P β z k == pos) := by
  unfold TwoBoundaryInput.nodeLit yv
  by_cases h0 : k = 0
  · subst h0; cases pos <;> simp [val]
  · by_cases hk : k < P.h
    · simp only [h0, hk, dite_false, dite_true, if_false, val, SAT.Literal.eval]
      have : (⟨P.n + (k - 1), by omega⟩ : Fin (P.n + (P.h - 1))) =
          Fin.natAdd P.n (⟨k - 1, by omega⟩ : Fin (P.h - 1)) := rfl
      rw [this, Fin.append_right]
    · simp only [h0, hk, dite_false, val]

lemma negTerm_eval (x : Fin P.n → Bool) (z : Fin (P.h - 1) → Bool) (T : Term P.n) :
    SAT.Clause.eval (Fin.append x z) (P.negTerm T) = !Term.eval x T := by
  unfold TwoBoundaryInput.negTerm SAT.Clause.eval Term.eval
  have key : (∃ l' ∈ T.image (fun l : SAT.Literal (Fin P.n) =>
      (⟨Fin.castAdd (P.h - 1) l.variable, !l.positive⟩ : SAT.Literal (Fin (P.n + (P.h - 1))))),
        l'.eval (Fin.append x z) = true) ↔ ¬ ∀ l ∈ T, l.eval x = true := by
    simp only [Finset.mem_image, SAT.Literal.eval]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, h2⟩ hall
      have := hall l hl
      simp only [Fin.append_left] at h2
      cases hx : x l.variable <;> cases hp : l.positive <;> simp_all
    · intro h
      push Not at h
      obtain ⟨l, hl, h2⟩ := h
      refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
      simp only [Fin.append_left]
      cases hx : x l.variable <;> cases hp : l.positive <;> simp_all
  rw [decide_eq_decide.mpr key, decide_not]

lemma edge_sem (β : Bool) (x : Fin P.n → Bool) (z : Fin (P.h - 1) → Bool) (e : Fin P.h)
    (T : Term P.n) :
    (∀ C ∈ P.edgeClauses β e T, SAT.Clause.eval (Fin.append x z) C = true) ↔
      (Term.eval x T = true → yv P β z e = yv P β z (e + 1)) := by
  unfold TwoBoundaryInput.edgeClauses
  simp only [Finset.mem_union, or_imp, forall_and]
  rw [subst_sem, subst_sem, negTerm_eval, node_val, node_val, node_val, node_val]
  cases Term.eval x T <;> cases yv P β z e <;> cases yv P β z (e + 1) <;> simp

lemma lift_eval (x : Fin P.n → Bool) (z : Fin (P.h - 1) → Bool) (C : SAT.Clause (Fin P.n)) :
    SAT.Clause.eval (Fin.append x z) (C.image P.liftLit) = SAT.Clause.eval x C := by
  unfold SAT.Clause.eval TwoBoundaryInput.liftLit
  simp [SAT.Literal.eval, Fin.append_left]

abbrev good (β : Bool) (x : Fin P.n → Bool) (z : Fin (P.h - 1) → Bool) : Prop :=
  ∀ e : Fin P.h, dnfEval x (P.terms e) = true → yv P β z e = yv P β z (e + 1)

lemma path_sem (β : Bool) (x : Fin P.n → Bool) (z : Fin (P.h - 1) → Bool) :
    SAT.CNF.eval (Fin.append x z) (P.pathQuery β) = true ↔
      (SAT.CNF.eval x P.B = true ∧ good P β x z) := by
  unfold SAT.CNF.eval TwoBoundaryInput.pathQuery good
  simp only [decide_eq_true_eq, Finset.mem_union, or_imp, forall_and, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, lift_eval, Finset.mem_biUnion,
    Finset.mem_univ, true_and, List.mem_toFinset]
  apply and_congr Iff.rfl
  constructor
  · intro H e hd
    unfold dnfEval at hd
    obtain ⟨T, hT, hTe⟩ := of_decide_eq_true hd
    exact (edge_sem P β x z e T).1 (fun C hC => H C e T hT hC) hTe
  · intro H C e T hT hC
    refine (edge_sem P β x z e T).2 (fun hTe => H e ?_) C hC
    unfold dnfEval
    exact decide_eq_true ⟨T, hT, hTe⟩

def flip (e0 : Fin P.h) (z : Fin (P.h - 1) → Bool) : Fin (P.h - 1) → Bool :=
  fun i => if (e0 : ℕ) ≤ i then !z i else z i

lemma flip_flip (e0 : Fin P.h) (z : Fin (P.h - 1) → Bool) : flip P e0 (flip P e0 z) = z := by
  funext i; unfold flip; split_ifs <;> simp

lemma yv_flip (e0 : Fin P.h) (β : Bool) (z : Fin (P.h - 1) → Bool) (k : ℕ) :
    yv P (!β) (flip P e0 z) k = if (e0 : ℕ) < k then !yv P β z k else yv P β z k := by
  unfold yv flip
  have := e0.isLt
  split_ifs <;> first | rfl | omega | (simp_all <;> omega) | simp_all

lemma good_flip (x : Fin P.n → Bool) (e0 : Fin P.h) (he0 : dnfEval x (P.terms e0) = false)
    (β : Bool) (z : Fin (P.h - 1) → Bool) :
    good P (!β) x (flip P e0 z) ↔ good P β x z := by
  unfold good
  apply forall_congr'
  intro e
  by_cases he : e = e0
  · subst he; simp [he0]
  · have hne : (e : ℕ) ≠ e0 := fun h => he (Fin.ext h)
    rw [yv_flip, yv_flip]
    by_cases h1 : (e0 : ℕ) < e
    · rw [if_pos h1, if_pos (by omega)]; simp
    · rw [if_neg h1, if_neg (by omega)]

lemma good_const (x : Fin P.n → Bool) (hall : ∀ e, dnfEval x (P.terms e) = true)
    (hP : 1 ≤ P.h) (β : Bool) (z : Fin (P.h - 1) → Bool) :
    good P β x z ↔ (β = false ∧ z = fun _ => false) := by
  constructor
  · intro H
    have key : ∀ k ≤ P.h, yv P β z k = false := by
      intro k
      induction k with
      | zero => intro _; simp [yv]
      | succ k ih =>
        intro hk
        have := H ⟨k, by omega⟩ (hall _)
        simp only at this
        rw [← this]; exact ih (by omega)
    refine ⟨?_, ?_⟩
    · have := key P.h le_rfl
      simpa [yv, show P.h ≠ 0 by omega] using this
    · funext i
      have := key (i + 1) (by omega)
      simpa [yv, show (i : ℕ) + 1 < P.h by omega] using this
  · rintro ⟨rfl, rfl⟩ e _
    unfold yv
    split_ifs <;> rfl

end ExactOneHSPointwise

open ExactOneHS.Counting OAI.Algorithms.SubexponentialSAT ExactOneHSPointwise in
theorem solution (P : TwoBoundaryInput) (hP : 1 ≤ P.h) (x : Fin P.n → Bool) :
    (P.extensionCount false x : ℤ) - (P.extensionCount true x : ℤ) =
      if P.H x = true then 1 else 0 := by
  have hc : ∀ β, P.extensionCount β x =
      (Finset.univ.filter fun z => SAT.CNF.eval x P.B = true ∧ good P β x z).card := by
    intro β
    unfold TwoBoundaryInput.extensionCount
    simp only [path_sem]
  rw [hc, hc]
  unfold TwoBoundaryInput.H
  by_cases hB : SAT.CNF.eval x P.B = true
  · by_cases hall : ∀ j, dnfEval x (P.terms j) = true
    · have e0 : (Finset.univ.filter fun z => SAT.CNF.eval x P.B = true ∧ good P false x z) =
          {fun _ => false} := by
        ext z; simp [hB, good_const P x hall hP]
      have e1 : (Finset.univ.filter fun z => SAT.CNF.eval x P.B = true ∧ good P true x z) =
          ∅ := by
        ext z; simp [good_const P x hall hP]
      rw [e0, e1]; simp [hB, hall]
    · push Not at hall
      obtain ⟨e0, he0⟩ := hall
      have he0' : dnfEval x (P.terms e0) = false := by simpa using he0
      have : (Finset.univ.filter fun z => SAT.CNF.eval x P.B = true ∧ good P false x z).card =
          (Finset.univ.filter fun z => SAT.CNF.eval x P.B = true ∧ good P true x z).card := by
        apply Finset.card_nbij' (flip P e0) (flip P e0)
        · intro z hz
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
          exact ⟨hz.1, (good_flip P x e0 he0' false z).2 hz.2⟩
        · intro z hz
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
          exact ⟨hz.1, (good_flip P x e0 he0' true z).2 hz.2⟩
        · intro z _; exact flip_flip P e0 z
        · intro z _; exact flip_flip P e0 z
      rw [this]
      have : ¬ (∀ j, dnfEval x (P.terms j) = true) := fun h => by simp [h e0] at he0'
      simp [this]
  · simp [hB]
