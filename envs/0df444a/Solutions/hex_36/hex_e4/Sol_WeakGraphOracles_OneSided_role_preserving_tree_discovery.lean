-- Prove2me | solution 1 for WeakGraphOracles.OneSided.role_preserving_tree_discovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:25:34.226267+00:00
-- url     : https://prove2.me/submissions/c256c6eb-c0ef-4653-b083-fd2d5dca190b

import Mathlib
import Definitions.hex_5e.hex_98.Def_WeakGraphOracles_OneSided_testing
set_option autoImplicit false
namespace WeakGraphOracles.OneSided
namespace W8
open scoped ENNReal
noncomputable def prob {X : Type} (μ : PMF X) (P : X → Prop) : ℝ≥0∞ :=
  μ.toOuterMeasure {x | P x}
lemma eventProbability_eq {X : Type} (μ : PMF X) (P : X → Prop) :
    eventProbability μ P = (prob μ P).toReal := by
  classical
  unfold eventProbability prob
  congr 1
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_setOf_eq]
lemma prob_le_one {X : Type} (μ : PMF X) (P : X → Prop) : prob μ P ≤ 1 := by
  unfold prob
  calc μ.toOuterMeasure {x | P x} ≤ μ.toOuterMeasure Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ _)
    _ = 1 := μ.toOuterMeasure_apply_eq_one_iff _ |>.2 (Set.subset_univ _)
lemma prob_ne_top {X : Type} (μ : PMF X) (P : X → Prop) : prob μ P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one μ P)
lemma prob_mono {X : Type} (μ : PMF X) {P P' : X → Prop} (h : ∀ x, P x → P' x) :
    prob μ P ≤ prob μ P' :=
  MeasureTheory.measure_mono (fun x hx => h x hx)
lemma prob_mono_support {X : Type} (μ : PMF X) {P P' : X → Prop}
    (h : ∀ x ∈ μ.support, P x → P' x) : prob μ P ≤ prob μ P' := by
  unfold prob
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hp : P x
    · simp [Set.indicator, hp, h x hx hp]
    · simp [Set.indicator, hp]
  · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [Set.indicator, this]
lemma prob_bind {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) :
    prob (μ.bind f) P = ∑' x, μ x * prob (f x) P :=
  PMF.toOuterMeasure_bind_apply _ _ _
lemma prob_map {X Y : Type} (μ : PMF X) (f : X → Y) (P : Y → Prop) :
    prob (μ.map f) P = prob μ (fun x => P (f x)) :=
  PMF.toOuterMeasure_map_apply _ _ _
lemma prob_pure {X : Type} (x : X) (P : X → Prop) [Decidable (P x)] :
    prob (PMF.pure x) P = if P x then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  simp
lemma prob_not {X : Type} (μ : PMF X) (P : X → Prop) :
    prob μ (fun x => ¬ P x) = 1 - prob μ P := by
  have h : prob μ P + prob μ (fun x => ¬ P x) = 1 := by
    unfold prob
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    have : ∀ x, ({x | P x} : Set X).indicator μ x + ({x | ¬ P x} : Set X).indicator μ x = μ x := by
      intro x
      by_cases hx : P x <;> simp [Set.indicator, hx]
    simp only [this]
    exact μ.tsum_coe
  rw [← h, ENNReal.add_sub_cancel_left (prob_ne_top μ P)]
lemma prob_or_le {X : Type} (μ : PMF X) (P P' : X → Prop) :
    prob μ (fun x => P x ∨ P' x) ≤ prob μ P + prob μ P' := by
  unfold prob
  have : {x | P x ∨ P' x} = {x | P x} ∪ {x | P' x} := rfl
  rw [this]
  exact MeasureTheory.measure_union_le _ _
lemma prob_bind_ge {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, c ≤ prob (f x) P) : c ≤ prob (μ.bind f) P := by
  rw [prob_bind]
  calc c = ∑' x, μ x * c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ ∑' x, μ x * prob (f x) P := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ μ.support
      · gcongr; exact h x hx
      · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [this]
lemma prob_bind_le {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, prob (f x) P ≤ c) : prob (μ.bind f) P ≤ c := by
  rw [prob_bind]
  calc ∑' x, μ x * prob (f x) P ≤ ∑' x, μ x * c := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ μ.support
        · gcongr; exact h x hx
        · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [this]
    _ = c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
lemma prob_eq_tsum {X : Type} (μ : PMF X) (P : X → Prop) :
    prob μ P = ∑' x, μ x * prob (PMF.pure x) P := by
  rw [← prob_bind, PMF.bind_pure]
lemma prob_of_forall {X : Type} (μ : PMF X) {P : X → Prop} (h : ∀ x, P x) : prob μ P = 1 := by
  unfold prob
  have : {x | P x} = Set.univ := Set.eq_univ_of_forall h
  rw [this]
  exact μ.toOuterMeasure_apply_eq_one_iff _ |>.2 (Set.subset_univ _)
lemma prob_of_forall_not {X : Type} (μ : PMF X) {P : X → Prop} (h : ∀ x, ¬ P x) :
    prob μ P = 0 := by
  unfold prob
  have : {x | P x} = ∅ := Set.eq_empty_of_forall_notMem h
  rw [this]
  exact MeasureTheory.measure_empty
lemma prob_pure_of {X : Type} (x : X) (P : X → Prop) (h : P x) : prob (PMF.pure x) P = 1 := by
  classical
  rw [prob_pure]; simp [h]
lemma prob_pure_of_not {X : Type} (x : X) (P : X → Prop) (h : ¬ P x) :
    prob (PMF.pure x) P = 0 := by
  classical
  rw [prob_pure]; simp [h]
inductive Prog (Q R α : Type) : Type 1
  | ret (a : α) : Prog Q R α
  | ask (q : Q) (k : R → Prog Q R α) : Prog Q R α
  | rand (β : Type) (μ : PMF β) (k : β → Prog Q R α) : Prog Q R α
namespace Prog
variable {Q R α β γ : Type}
def bind : Prog Q R α → (α → Prog Q R β) → Prog Q R β
  | ret a, f => f a
  | ask q k, f => ask q (fun r => bind (k r) f)
  | rand B μ k, f => rand B μ (fun b => bind (k b) f)
noncomputable def run (K : Q → PMF R) : Prog Q R α → PMF (α × List (Q × R))
  | ret a => PMF.pure (a, [])
  | ask q k => (K q).bind fun r => (run K (k r)).map fun o => (o.1, (q, r) :: o.2)
  | rand B μ k => μ.bind fun b => run K (k b)
@[simp] lemma run_ret (K : Q → PMF R) (a : α) : run K (ret a : Prog Q R α) = PMF.pure (a, []) := rfl
@[simp] lemma run_ask (K : Q → PMF R) (q : Q) (k : R → Prog Q R α) :
    run K (ask q k) = (K q).bind fun r => (run K (k r)).map fun o => (o.1, (q, r) :: o.2) := rfl
@[simp] lemma run_rand (K : Q → PMF R) (B : Type) (μ : PMF B) (k : B → Prog Q R α) :
    run K (rand B μ k) = μ.bind fun b => run K (k b) := rfl
theorem run_bind (K : Q → PMF R) (p : Prog Q R α) (f : α → Prog Q R β) :
    run K (p.bind f) =
      (run K p).bind fun o => (run K (f o.1)).map fun o' => (o'.1, o.2 ++ o'.2) := by
  induction p with
  | ret a =>
    simp only [bind, run_ret, PMF.pure_bind, List.nil_append]
    exact (PMF.map_id _).symm
  | ask q k ih =>
    simp only [bind, run_ask, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
    congr 1; funext r
    congr 1; funext o
    simp only [Function.comp, PMF.map_comp]
    congr 1
  | rand B μ k ih =>
    simp only [bind, run_rand, ih, PMF.bind_bind]
inductive Bounded : Prog Q R α → ℕ → Prop
  | ret (a : α) (d : ℕ) : Bounded (ret a) d
  | ask (q : Q) (k : R → Prog Q R α) (d : ℕ) : (∀ r, Bounded (k r) d) → Bounded (ask q k) (d + 1)
  | rand (B : Type) (μ : PMF B) (k : B → Prog Q R α) (d : ℕ) :
      (∀ b, Bounded (k b) d) → Bounded (rand B μ k) d
theorem Bounded.mono {p : Prog Q R α} {d d' : ℕ} (h : Bounded p d) (hd : d ≤ d') :
    Bounded p d' := by
  induction h generalizing d' with
  | ret a d => exact Bounded.ret a d'
  | ask q k d _ ih =>
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
    exact Bounded.ask q k d'' fun r => ih r (by omega)
  | rand B μ k d _ ih => exact Bounded.rand B μ k d' fun b => ih b hd
theorem Bounded.bind {p : Prog Q R α} {f : α → Prog Q R β} {d e : ℕ} (hp : Bounded p d)
    (hf : ∀ a, Bounded (f a) e) : Bounded (p.bind f) (d + e) := by
  induction hp with
  | ret a d => exact (hf a).mono (by omega)
  | ask q k d _ ih =>
    rw [show d + 1 + e = (d + e) + 1 by omega]
    exact Bounded.ask q _ _ fun r => ih r
  | rand B μ k d _ ih => exact Bounded.rand B μ _ _ fun b => ih b
inductive QueriesIn (S : Q → Prop) : Prog Q R α → Prop
  | ret (a : α) : QueriesIn S (ret a)
  | ask (q : Q) (k : R → Prog Q R α) : S q → (∀ r, QueriesIn S (k r)) → QueriesIn S (ask q k)
  | rand (B : Type) (μ : PMF B) (k : B → Prog Q R α) :
      (∀ b, QueriesIn S (k b)) → QueriesIn S (rand B μ k)
theorem QueriesIn.bind {S : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (hp : QueriesIn S p) (hf : ∀ a, QueriesIn S (f a)) : QueriesIn S (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | ask q k hq _ ih => exact QueriesIn.ask q _ hq fun r => ih r
  | rand B μ k _ ih => exact QueriesIn.rand B μ _ fun b => ih b
def seq (p q : Prog Q R Unit) : Prog Q R Unit := p.bind fun _ => q
def rep (p : Prog Q R Unit) : ℕ → Prog Q R Unit
  | 0 => ret ()
  | m + 1 => p.bind fun _ => rep p m
theorem Bounded.seq {p q : Prog Q R Unit} {d e : ℕ} (hp : Bounded p d) (hq : Bounded q e) :
    Bounded (p.seq q) (d + e) := hp.bind fun _ => hq
theorem Bounded.rep {p : Prog Q R Unit} {d : ℕ} (hp : Bounded p d) (m : ℕ) :
    Bounded (p.rep m) (m * d) := by
  induction m with
  | zero => exact Bounded.ret () _
  | succ m ih =>
    rw [show (m + 1) * d = d + m * d by ring]
    exact hp.bind fun _ => ih
theorem QueriesIn.seq {S : Q → Prop} {p q : Prog Q R Unit} (hp : QueriesIn S p)
    (hq : QueriesIn S q) : QueriesIn S (p.seq q) := hp.bind fun _ => hq
theorem QueriesIn.rep {S : Q → Prop} {p : Prog Q R Unit} (hp : QueriesIn S p) (m : ℕ) :
    QueriesIn S (p.rep m) := by
  induction m with
  | zero => exact QueriesIn.ret ()
  | succ m ih => exact hp.bind fun _ => ih
def MonoEvent (E : List (Q × R) → Prop) : Prop :=
  ∀ t₁ t₂, (E t₁ ∨ E t₂) → E (t₁ ++ t₂)
theorem prob_seq_left (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p q : Prog Q R Unit) :
    prob (run K p) (fun o => E o.2) ≤ prob (run K (p.seq q)) (fun o => E o.2) := by
  rw [seq, run_bind, prob_bind, prob_eq_tsum]
  refine ENNReal.tsum_le_tsum fun o => ?_
  gcongr
  by_cases h : E o.2
  · rw [prob_pure_of o (fun o => E o.2) h, prob_map, prob_of_forall]
    intro o'; exact hE _ _ (Or.inl h)
  · rw [prob_pure_of_not o (fun o => E o.2) h]; exact bot_le
theorem prob_seq_right (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p q : Prog Q R Unit) :
    prob (run K q) (fun o => E o.2) ≤ prob (run K (p.seq q)) (fun o => E o.2) := by
  rw [seq, run_bind]
  refine prob_bind_ge _ _ _ _ fun o _ => ?_
  rw [prob_map]
  exact prob_mono _ fun o' h => hE _ _ (Or.inr h)
theorem prob_rep (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p : Prog Q R Unit) (c : ℝ≥0∞) (hc : c ≤ prob (run K p) (fun o => E o.2)) (m : ℕ) :
    1 - (1 - c) ^ m ≤ prob (run K (p.rep m)) (fun o => E o.2) := by
  have key : ∀ m, prob (run K (p.rep m)) (fun o => ¬ E o.2) ≤ (1 - c) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [rep, run_ret, pow_zero]
      exact prob_le_one _ _
    | succ m ih =>
      simp only [rep]
      rw [run_bind, prob_bind]
      calc ∑' o, run K p o * prob ((run K (p.rep m)).map fun o' => (o'.1, o.2 ++ o'.2))
              (fun o => ¬ E o.2)
          ≤ ∑' o, run K p o * (prob (PMF.pure o) (fun o => ¬ E o.2) *
              prob (run K (p.rep m)) (fun o => ¬ E o.2)) := by
            refine ENNReal.tsum_le_tsum fun o => ?_
            gcongr
            rw [prob_map]
            by_cases h : E o.2
            · rw [prob_of_forall_not]
              · exact bot_le
              intro o' h'; exact h' (hE _ _ (Or.inl h))
            · rw [prob_pure_of o (fun o => ¬ E o.2) h, one_mul]
              exact prob_mono _ fun o' h' h'' => h' (hE _ _ (Or.inr h''))
        _ = prob (run K p) (fun o => ¬ E o.2) * prob (run K (p.rep m)) (fun o => ¬ E o.2) := by
            rw [prob_eq_tsum (run K p), ← ENNReal.tsum_mul_right]
            congr 1; funext o; ring
        _ ≤ (1 - c) * (1 - c) ^ m := by
            gcongr
            rw [prob_not]
            exact tsub_le_tsub_left hc _
        _ = (1 - c) ^ (m + 1) := by ring
  have h1 := key m
  rw [prob_not] at h1
  have hle := prob_le_one (run K (p.rep m)) (fun o => E o.2)
  calc 1 - (1 - c) ^ m ≤ 1 - (1 - prob (run K (p.rep m)) (fun o => E o.2)) :=
        tsub_le_tsub_left h1 _
    _ = prob (run K (p.rep m)) (fun o => E o.2) := ENNReal.sub_sub_cancel ENNReal.one_ne_top hle
noncomputable def piList {ι X : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X) :
    List ι → PMF (ι → X)
  | [] => PMF.pure fun _ => x0
  | i :: l => (μ i).bind fun x => (piList μ x0 l).map fun f => Function.update f i x
theorem piList_bind_eval {ι X Y : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X)
    (l : List ι) (i : ι) (hi : i ∈ l) (g : X → PMF Y) :
    (piList μ x0 l).bind (fun f => g (f i)) = (μ i).bind g := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [piList, PMF.bind_bind, PMF.bind_map]
    by_cases hij : i = j
    · subst hij
      congr 1; funext x
      simp only [Function.comp_def, Function.update_self]
      exact PMF.bind_const _ _
    · have hil : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h hij
        · exact h
      simp only [Function.comp_def, Function.update_of_ne hij]
      rw [ih hil]
      exact PMF.bind_const _ _
theorem piList_support {ι X : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X)
    (l : List ι) (f : ι → X) (hf : f ∈ (piList μ x0 l).support) (i : ι) :
    f i ∈ (μ i).support ∨ f i = x0 := by
  induction l generalizing f with
  | nil =>
    simp only [piList, PMF.support_pure, Set.mem_singleton_iff] at hf
    subst hf; exact Or.inr rfl
  | cons j l ih =>
    simp only [piList, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hf
    obtain ⟨x, hx, g, hg, rfl⟩ := hf
    by_cases hij : i = j
    · subst hij; left; simpa using hx
    · rw [Function.update_of_ne hij]; exact ih g hg
noncomputable def derandAux [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool) :
    Prog Q R α → List (Q × R) → (d : ℕ) → PMF (QueryTree Q R d)
  | ret _, pre, _ => PMF.pure (QueryTree.stop (acc pre))
  | ask _ _, pre, 0 => PMF.pure (QueryTree.stop (acc pre))
  | ask q k, pre, d + 1 =>
      (piList (fun r => derandAux acc (k r) (pre ++ [(q, r)]) d) (QueryTree.stop true)
        (Finset.univ : Finset R).toList).map (QueryTree.ask q)
  | rand _ μ k, pre, d => μ.bind fun b => derandAux acc (k b) pre d
noncomputable def toPolicy [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool)
    (p : Prog Q R α) (d : ℕ) : RandomPolicy Q R d :=
  derandAux acc p [] d
theorem executePolicy_toPolicy [Fintype R] [DecidableEq R] (K : Q → PMF R)
    (acc : List (Q × R) → Bool) (p : Prog Q R α) (d : ℕ) (hb : Bounded p d) :
    executePolicy K (toPolicy acc p d) = (run K p).map fun o => (acc o.2, o.2) := by
  have key : ∀ pre, (derandAux acc p pre d).bind (executeTree K) =
      (run K p).map fun o => (acc (pre ++ o.2), o.2) := by
    induction hb with
    | ret a d =>
      intro pre
      simp [derandAux, executeTree, run_ret, PMF.pure_bind, PMF.pure_map]
    | ask q k d _ ih =>
      intro pre
      simp only [derandAux, PMF.bind_map, run_ask, PMF.map_bind]
      have h1 : (executeTree K ∘ QueryTree.ask q) = fun f : R → QueryTree Q R d =>
          (K q).bind fun r => (executeTree K (f r)).map fun out => (out.1, (q, r) :: out.2) := by
        funext f; rfl
      rw [h1, PMF.bind_comm]
      congr 1; funext r
      rw [piList_bind_eval _ _ _ r (by simp) (fun t => (executeTree K t).map
        fun out => (out.1, (q, r) :: out.2)), ← PMF.map_bind, ih r, PMF.map_comp, PMF.map_comp]
      congr 1; funext o
      simp
    | rand B μ k d _ ih =>
      intro pre
      simp only [derandAux, PMF.bind_bind, run_rand, PMF.map_bind]
      congr 1; funext b
      exact ih b pre
  have := key []
  simpa [executePolicy, toPolicy] using this
theorem toPolicy_allowed [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool)
    (p : Prog Q R α) (d : ℕ) (S : Q → Prop) (hS : QueriesIn S p) :
    ∀ t ∈ (toPolicy acc p d).support, ∀ (P : {m : ℕ} → QueryTree Q R m → Prop),
      (∀ {m} (b : Bool), P (QueryTree.stop (q := m) b)) →
      (∀ {m} (a : Q) (next : R → QueryTree Q R m), S a → (∀ r, P (next r)) →
        P (QueryTree.ask a next)) → P t := by
  intro t ht P hstop hask
  suffices H : ∀ (p : Prog Q R α), QueriesIn S p → ∀ pre d (t : QueryTree Q R d),
      t ∈ (derandAux acc p pre d).support → P t from H p hS [] d t ht
  intro p
  induction p with
  | ret a =>
    intro _ pre d t ht
    simp only [derandAux, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht; exact hstop _
  | ask q k ih =>
    intro hS pre d t ht
    cases hS with
    | ask _ _ hq hk =>
    cases d with
    | zero =>
      simp only [derandAux, PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht; exact hstop _
    | succ d =>
      simp only [derandAux, PMF.support_map, Set.mem_image] at ht
      obtain ⟨f, hf, rfl⟩ := ht
      refine hask q f hq fun r => ?_
      rcases piList_support _ _ _ f hf r with h | h
      · exact ih r (hk r) _ _ _ h
      · rw [h]; exact hstop _
  | rand B μ k ih =>
    intro hS pre d t ht
    cases hS with
    | rand _ _ _ hk =>
    simp only [derandAux, PMF.mem_support_bind_iff] at ht
    obtain ⟨b, _, hb⟩ := ht
    exact ih b (hk b) _ _ _ hb
end Prog
def replyEquiv (n : ℕ) : Reply n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ (Fin n × Fin n) where
  toFun
    | .noEdge => Sum.inl ()
    | .isolated => Sum.inr (Sum.inl ())
    | .neighbor w => Sum.inr (Sum.inr (Sum.inl w))
    | .edge u v => Sum.inr (Sum.inr (Sum.inr (u, v)))
  invFun
    | Sum.inl () => .noEdge
    | Sum.inr (Sum.inl ()) => .isolated
    | Sum.inr (Sum.inr (Sum.inl w)) => .neighbor w
    | Sum.inr (Sum.inr (Sum.inr (u, v))) => .edge u v
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | w | ⟨u, v⟩ <;> rfl
noncomputable instance (n : ℕ) : Fintype (Reply n) := Fintype.ofEquiv _ (replyEquiv n).symm
instance (n : ℕ) : Fintype (Query n) :=
  Fintype.ofEquiv (Unit ⊕ Fin n)
    { toFun := fun x => match x with
        | Sum.inl () => Query.randomEdge
        | Sum.inr v => Query.randomNeighbor v
      invFun := fun q => match q with
        | Query.randomEdge => Sum.inl ()
        | Query.randomNeighbor v => Sum.inr v
      left_inv := by intro x; rcases x with ⟨⟩ | v <;> rfl
      right_inv := by intro q; cases q <;> rfl }
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => G.Adj v w).card
noncomputable def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2
lemma card_orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (orientedEdges G).card = 2 * (edges G).card := by
  classical
  have h1 : (edges G) = G.edgeFinset := by unfold edges; congr
  rw [h1, ← G.sum_degrees_eq_twice_card_edges]
  unfold orientedEdges
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
open Classical in
lemma oracle_neighbor_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    oracle G (Query.randomNeighbor v) (Reply.neighbor w) =
      if G.Adj v w then ((deg G v : ℝ≥0∞))⁻¹ else 0 := by
  unfold oracle
  simp only
  by_cases h : G.Adj v w
  · rw [if_pos h]
    have hs : (Finset.univ.filter fun x => G.Adj v x).Nonempty := ⟨w, by simpa using h⟩
    rw [dif_pos hs]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show Reply.neighbor ⁻¹' {Reply.neighbor w} = ({w} : Set (Fin n)) by ext; simp,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
    rw [if_pos (by simpa using h)]
    rfl
  · rw [if_neg h]
    split_ifs with hs
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
        show Reply.neighbor ⁻¹' {Reply.neighbor w} = ({w} : Set (Fin n)) by ext; simp,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
      rw [if_neg (by simpa using h)]
    · simp [PMF.pure_apply]
lemma oracle_isolated_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    oracle G (Query.randomNeighbor v) Reply.isolated = if deg G v = 0 then 1 else 0 := by
  unfold oracle
  simp only
  split_ifs with hs h h
  · exfalso; unfold deg at h; rw [Finset.card_eq_zero] at h
    obtain ⟨x, hx⟩ := hs; rw [h] at hx; simp at hx
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show Reply.neighbor ⁻¹' {Reply.isolated} = (∅ : Set (Fin n)) by ext; simp]
    simp
  · simp [PMF.pure_apply]
  · exfalso; apply h; unfold deg; rw [Finset.card_eq_zero]
    by_contra h'; exact hs (Finset.nonempty_iff_ne_empty.2 (by convert h'))
open Classical in
lemma oracle_edge_apply {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    oracle G Query.randomEdge (Reply.edge u w) =
      if G.Adj u w then (((orientedEdges G).card : ℝ≥0∞))⁻¹ else 0 := by
  unfold oracle
  simp only
  by_cases h : G.Adj u w
  · rw [if_pos h]
    have hs : ((Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2).Nonempty :=
      ⟨(u, w), by simpa using h⟩
    rw [dif_pos hs]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.edge u w} = ({(u, w)} : Set _)
        by ext ⟨a, b⟩; simp,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
    rw [if_pos (by simpa using h)]
    rfl
  · rw [if_neg h]
    split_ifs with hs
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
        show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.edge u w} = ({(u, w)} : Set _)
          by ext ⟨a, b⟩; simp,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
      rw [if_neg (by simpa using h)]
    · simp [PMF.pure_apply]
lemma oracle_noEdge_apply {n : ℕ} (G : SimpleGraph (Fin n)) :
    oracle G Query.randomEdge Reply.noEdge = if (edges G).card = 0 then 1 else 0 := by
  have hc := card_orientedEdges G
  unfold oracle
  simp only
  split_ifs with hs h h
  · exfalso
    have : (orientedEdges G).card = 0 := by rw [hc, h]
    rw [Finset.card_eq_zero] at this
    obtain ⟨x, hx⟩ := hs
    have : x ∈ orientedEdges G := by unfold orientedEdges; convert hx
    simp_all
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.noEdge} = (∅ : Set _)
        by ext ⟨a, b⟩; simp]
    simp
  · simp [PMF.pure_apply]
  · exfalso; apply h
    have : (orientedEdges G).card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra h'
      exact hs (by unfold orientedEdges at h'; exact Finset.nonempty_iff_ne_empty.2 (by convert h'))
    omega
lemma oracle_support {n : ℕ} (G : SimpleGraph (Fin n)) (a : Query n) (r : Reply n)
    (hr : r ∈ (oracle G a).support) :
    (∀ u w, r = Reply.edge u w → a = Query.randomEdge ∧ G.Adj u w) ∧
    (∀ w, r = Reply.neighbor w → ∃ v, a = Query.randomNeighbor v ∧ G.Adj v w) ∧
    (r = Reply.isolated → ∃ v, a = Query.randomNeighbor v ∧ ∀ w, ¬ G.Adj v w) ∧
    (r = Reply.noEdge → a = Query.randomEdge ∧ G = ⊥) := by
  classical
  unfold oracle at hr
  cases a with
  | randomEdge =>
    simp only at hr
    split_ifs at hr with hs
    · rw [PMF.support_map, PMF.support_uniformOfFinset] at hr
      obtain ⟨⟨u, w⟩, hm, rfl⟩ := hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm
      refine ⟨fun u' w' he => ?_, fun w' he => ?_, fun he => ?_, fun he => ?_⟩
      · simp only [Reply.edge.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, hm⟩
      · cases he
      · cases he
      · cases he
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨(fun u w he => by cases he), (fun w he => by cases he), (fun he => by cases he),
        fun _ => ⟨rfl, ?_⟩⟩
      ext u w
      simp only [SimpleGraph.bot_adj, iff_false]
      intro h; exact hs ⟨(u, w), by simpa using h⟩
  | randomNeighbor v =>
    simp only at hr
    split_ifs at hr with hs
    · rw [PMF.support_map, PMF.support_uniformOfFinset] at hr
      obtain ⟨w, hm, rfl⟩ := hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm
      refine ⟨(fun u' w' he => by cases he), (fun w' he => ?_), (fun he => by cases he),
        (fun he => by cases he)⟩
      simp only [Reply.neighbor.injEq] at he; subst he; exact ⟨v, rfl, hm⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨(fun u w he => by cases he), (fun w he => by cases he), (fun _ => ⟨v, rfl, ?_⟩),
        (fun he => by cases he)⟩
      intro w h; exact hs ⟨w, by simpa using h⟩
def Disc {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H ∈ F, Nonempty (Appearance H G)
lemma free_iff_not_disc {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) :
    Free F G ↔ ¬ Disc F G := by
  unfold Free Disc
  simp only [not_exists, not_and, not_nonempty_iff]
lemma Disc.mono {n : ℕ} {F : Finset Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (hd : Disc F G) : Disc F G' := by
  obtain ⟨H, hH, ⟨c⟩⟩ := hd
  exact ⟨H, hH, ⟨(SimpleGraph.Copy.ofLE G G' h).comp c⟩⟩
lemma observedEdges_cons {n : ℕ} (x : Query n × Reply n) (t : List (Query n × Reply n)) :
    observedEdges (x :: t) = observedEdges [x] ∪ observedEdges t := by
  ext e
  simp only [observedEdges, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, r, h | h, hx⟩
    · exact Or.inl ⟨a, r, h, hx⟩
    · exact Or.inr ⟨a, r, h, hx⟩
  · rintro (⟨a, r, h, hx⟩ | ⟨a, r, h, hx⟩)
    · exact ⟨a, r, Or.inl h, hx⟩
    · exact ⟨a, r, Or.inr h, hx⟩
lemma observedEdges_append {n : ℕ} (t₁ t₂ : List (Query n × Reply n)) :
    observedEdges (t₁ ++ t₂) = observedEdges t₁ ∪ observedEdges t₂ := by
  ext e
  simp only [observedEdges, List.mem_append, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, r, h | h, hx⟩
    · exact Or.inl ⟨a, r, h, hx⟩
    · exact Or.inr ⟨a, r, h, hx⟩
  · rintro (⟨a, r, h, hx⟩ | ⟨a, r, h, hx⟩)
    · exact ⟨a, r, Or.inl h, hx⟩
    · exact ⟨a, r, Or.inr h, hx⟩
lemma observedGraph_mono {n : ℕ} {t t' : List (Query n × Reply n)}
    (h : observedEdges t ⊆ observedEdges t') : observedGraph t ≤ observedGraph t' :=
  SimpleGraph.fromEdgeSet_mono h
lemma monoEvent_disc {n : ℕ} (F : Finset Pattern) :
    Prog.MonoEvent (fun t : List (Query n × Reply n) => Disc F (observedGraph t)) := by
  intro t₁ t₂ h
  rcases h with h | h
  · exact h.mono (observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_left))
  · exact h.mono (observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_right))
def SuppT {n : ℕ} (G : SimpleGraph (Fin n)) (t : List (Query n × Reply n)) : Prop :=
  ∀ x ∈ t, x.2 ∈ (oracle G x.1).support
lemma observedGraph_le_of_suppT {n : ℕ} (G : SimpleGraph (Fin n))
    (t : List (Query n × Reply n)) (ht : SuppT G t) : observedGraph t ≤ G := by
  intro u w huw
  simp only [observedGraph, SimpleGraph.fromEdgeSet_adj, observedEdges, Set.mem_setOf_eq] at huw
  obtain ⟨⟨a, r, hm, hx⟩, hne⟩ := huw
  have hs := oracle_support G a r (ht _ hm)
  rcases hx with ⟨u', w', rfl, he⟩ | ⟨v, w', rfl, rfl, he⟩
  · have := (hs.1 u' w' rfl).2
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm
  · obtain ⟨v', hv', hadj⟩ := hs.2.1 w' rfl
    cases hv'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
lemma suppT_of_run {n : ℕ} {α : Type} (G : SimpleGraph (Fin n))
    (p : Prog (Query n) (Reply n) α) :
    ∀ o ∈ (Prog.run (oracle G) p).support, SuppT G o.2 := by
  induction p with
  | ret a =>
    intro o ho
    simp only [Prog.run_ret, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho; intro x hx; simp at hx
  | ask q k ih =>
    intro o ho
    simp only [Prog.run_ask, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
    obtain ⟨r, hr, o', ho', rfl⟩ := ho
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr
    · exact ih r o' ho' x hx
  | rand B μ k ih =>
    intro o ho
    simp only [Prog.run_rand, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, _, hb⟩ := ho
    exact ih b o hb
lemma suppT_of_tree {n q : ℕ} (G : SimpleGraph (Fin n)) (τ : QueryTree (Query n) (Reply n) q) :
    ∀ o ∈ (executeTree (oracle G) τ).support, SuppT G o.2 := by
  induction τ with
  | stop b =>
    intro o ho
    simp only [executeTree, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho; intro x hx; simp at hx
  | ask a next ih =>
    intro o ho
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
    obtain ⟨r, hr, o', ho', rfl⟩ := ho
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr
    · exact ih r o' ho' x hx
theorem observedGraph_le_of_run {n : ℕ} {α : Type} (G : SimpleGraph (Fin n))
    (p : Prog (Query n) (Reply n) α) :
    ∀ o ∈ (Prog.run (oracle G) p).support, observedGraph o.2 ≤ G :=
  fun o ho => observedGraph_le_of_suppT G _ (suppT_of_run G p o ho)
noncomputable def accF {n : ℕ} (F : Finset Pattern) (t : List (Query n × Reply n)) : Bool := by
  classical
  exact decide (¬ Disc F (observedGraph t))
noncomputable def tester {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) : Policy n d :=
  Prog.toPolicy (accF F) p d
noncomputable def discProb {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (G : SimpleGraph (Fin n)) : ℝ≥0∞ :=
  prob (Prog.run (oracle G) p) (fun o => Disc F (observedGraph o.2))
lemma allowedTree_true {n q : ℕ} (t : QueryTree (Query n) (Reply n) q) : AllowedTree true t := by
  induction t with
  | stop b => trivial
  | ask a next ih => exact ⟨fun _ => rfl, ih⟩
theorem tester_valid_gen1 {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) : ValidPolicy true (tester F p d) := fun t _ => allowedTree_true t
theorem tester_valid_rn {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hp : Prog.QueriesIn (fun a => a ≠ Query.randomEdge) p) :
    ValidPolicy false (tester F p d) := by
  intro t ht
  exact Prog.toPolicy_allowed (accF F) p d _ hp t ht (fun {m} t => AllowedTree false t)
    (fun _ => trivial) (fun a next ha hn => ⟨fun h => absurd h ha, hn⟩)
lemma acceptProbability_tester {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) :
    acceptProbability (tester F p d) G =
      (prob (Prog.run (oracle G) p) (fun o => ¬ Disc F (observedGraph o.2))).toReal := by
  unfold acceptProbability WeakGraphOracles.OneSided.run tester
  rw [eventProbability_eq, Prog.executePolicy_toPolicy _ _ _ _ hb, prob_map]
  congr 2
  funext o
  simp [accF]
theorem tester_accept_free {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) (hG : Free F G) :
    acceptProbability (tester F p d) G = 1 := by
  rw [acceptProbability_tester F p d hb G]
  have : prob (Prog.run (oracle G) p) (fun o => ¬ Disc F (observedGraph o.2)) = 1 := by
    unfold prob
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro o ho hd
    exact (free_iff_not_disc F G).1 hG (hd.mono (observedGraph_le_of_run G p o ho))
  rw [this]; rfl
theorem tester_reject {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) :
    1 - acceptProbability (tester F p d) G = (discProb F p G).toReal := by
  rw [acceptProbability_tester F p d hb G, prob_not,
    ENNReal.toReal_sub_of_le (prob_le_one _ _) ENNReal.one_ne_top]
  simp [discProb]
lemma suppT_observed {n : ℕ} (G : SimpleGraph (Fin n)) (t : List (Query n × Reply n))
    (ht : SuppT G t) : SuppT (observedGraph t) t := by
  have hle := observedGraph_le_of_suppT G t ht
  intro x hx
  have hs := oracle_support G x.1 x.2 (ht x hx)
  obtain ⟨a, r⟩ := x
  simp only at hs ⊢
  rw [PMF.mem_support_iff]
  cases r with
  | noEdge =>
    obtain ⟨rfl, hG⟩ := hs.2.2.2 rfl
    subst hG
    have hb : observedGraph t = ⊥ := le_bot_iff.1 hle
    rw [oracle_noEdge_apply, if_pos]
    · exact one_ne_zero
    · rw [hb]
      unfold edges
      simp
  | isolated =>
    obtain ⟨v, rfl, hv⟩ := hs.2.2.1 rfl
    rw [oracle_isolated_apply, if_pos]
    · exact one_ne_zero
    · classical
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw; exact hv w (hle hw)
  | neighbor w =>
    obtain ⟨v, rfl, hv⟩ := hs.2.1 w rfl
    classical
    have hadj : (observedGraph t).Adj v w := by
      simp only [observedGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨_, _, hx, Or.inr ⟨v, w, rfl, rfl, rfl⟩⟩, hv.ne⟩
    rw [oracle_neighbor_apply, if_pos hadj]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  | edge u w =>
    obtain ⟨rfl, hv⟩ := hs.1 u w rfl
    classical
    have hadj : (observedGraph t).Adj u w := by
      simp only [observedGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨_, _, hx, Or.inl ⟨u, w, rfl, rfl⟩⟩, hv.ne⟩
    rw [oracle_edge_apply, if_pos hadj]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
lemma mem_support_tree_of_suppT {n q : ℕ} (G G0 : SimpleGraph (Fin n))
    (τ : QueryTree (Query n) (Reply n) q) :
    ∀ o ∈ (executeTree (oracle G) τ).support, SuppT G0 o.2 →
      o ∈ (executeTree (oracle G0) τ).support := by
  induction τ with
  | stop b =>
    intro o ho _
    simpa [executeTree] using ho
  | ask a next ih =>
    intro o ho h0
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho ⊢
    obtain ⟨r, _, o', ho', rfl⟩ := ho
    refine ⟨r, h0 (a, r) (by simp), o', ih r o' ho' fun x hx => h0 x (by simp [hx]), rfl⟩
theorem reject_le_disc {n q : ℕ} (F : Finset Pattern) (A : Policy n q)
    (hfree : ∀ G' : SimpleGraph (Fin n), Free F G' → acceptProbability A G' = 1)
    (G : SimpleGraph (Fin n)) :
    1 - acceptProbability A G ≤
      (prob (run A G) (fun out => Disc F (observedGraph out.2))).toReal := by
  unfold acceptProbability
  rw [eventProbability_eq, ← ENNReal.toReal_one,
    ← ENNReal.toReal_sub_of_le (prob_le_one _ _) ENNReal.one_ne_top, ← prob_not]
  refine ENNReal.toReal_mono (prob_ne_top _ _) (prob_mono_support _ ?_)
  intro o ho hrej
  by_contra hnd
  unfold WeakGraphOracles.OneSided.run executePolicy at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨τ, hτ, ho⟩ := ho
  set G0 := observedGraph o.2
  have hsup : SuppT G o.2 := suppT_of_tree G τ o ho
  have ho0 : o ∈ (executeTree (oracle G0) τ).support :=
    mem_support_tree_of_suppT G G0 τ o ho (suppT_observed G o.2 hsup)
  have hacc := hfree G0 ((free_iff_not_disc F G0).2 hnd)
  unfold acceptProbability at hacc
  rw [eventProbability_eq, ENNReal.toReal_eq_one_iff] at hacc
  unfold prob at hacc
  rw [PMF.toOuterMeasure_apply_eq_one_iff] at hacc
  apply hrej
  apply hacc
  unfold WeakGraphOracles.OneSided.run executePolicy
  rw [PMF.mem_support_bind_iff]
  exact ⟨τ, hτ, ho0⟩
def fakeReply {n : ℕ} : Query n → Reply n
  | Query.randomEdge => Reply.noEdge
  | Query.randomNeighbor _ => Reply.isolated
noncomputable def pretend {n : ℕ} {α : Type} :
    Prog (Query n) (Reply n) α → Prog (Query n) (Reply n) α
  | Prog.ret a => Prog.ret a
  | Prog.ask q k => Prog.rand Bool (PMF.uniformOfFintype Bool) fun b =>
      if b then Prog.ask q (fun r => pretend (k r)) else pretend (k (fakeReply q))
  | Prog.rand B μ k => Prog.rand B μ fun b => pretend (k b)
theorem Prog.Bounded.pretend {n : ℕ} {α : Type} {p : Prog (Query n) (Reply n) α} {d : ℕ}
    (hb : p.Bounded d) : (W8.pretend p).Bounded d := by
  induction hb with
  | ret a d => exact Prog.Bounded.ret a d
  | ask q k d _ ih =>
    refine Prog.Bounded.rand _ _ _ _ fun b => ?_
    cases b
    · exact (ih _).mono (Nat.le_succ d)
    · exact Prog.Bounded.ask q _ d ih
  | rand B μ k d _ ih => exact Prog.Bounded.rand _ _ _ _ ih
theorem Prog.QueriesIn.pretend {n : ℕ} {α : Type} {S : Query n → Prop}
    {p : Prog (Query n) (Reply n) α} (hp : p.QueriesIn S) : (W8.pretend p).QueriesIn S := by
  induction hp with
  | ret a => exact Prog.QueriesIn.ret a
  | ask q k hq _ ih =>
    refine Prog.QueriesIn.rand _ _ _ fun b => ?_
    cases b
    · exact ih _
    · exact Prog.QueriesIn.ask q _ hq ih
  | rand B μ k _ ih => exact Prog.QueriesIn.rand _ _ _ ih
lemma mem_copyEdges {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G)
    (e : Sym2 (Fin n)) :
    e ∈ copyEdges c ↔ ∃ a b, H.graph.Adj a b ∧ e = s(c a, c b) := by
  classical
  unfold copyEdges edges
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨c.toHom.map_adj hab, a, b, hab, rfl⟩
theorem le_deletionDistance {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n))
    (H : Pattern) (hH : H ∈ F) (C : Finset (Appearance H G)) (hC : EdgeDisjoint C) :
    (C.card : ℝ≥0∞) ≤ deletionDistance F G := by
  classical
  unfold deletionDistance
  refine le_iInf fun D => le_iInf fun _ => le_iInf fun hfree => ?_
  have key : ∀ c ∈ C, ∃ e, e ∈ D ∧ e ∈ copyEdges c := by
    intro c hc
    by_contra hno
    push Not at hno
    have hfH := hfree H hH
    refine hfH.false ⟨⟨c, fun {a b} hab => ?_⟩, c.injective⟩
    simp only [delete, SimpleGraph.deleteEdges_adj]
    exact ⟨c.toHom.map_adj hab, fun hmem => hno _ hmem ((mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩)⟩
  choose f hfD hfc using key
  have : C.attach.card ≤ D.card := by
    refine Finset.card_le_card_of_injOn (fun x => f x.1 x.2) (fun x _ => hfD x.1 x.2) ?_
    intro x _ y _ hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hd := hC x.1 x.2 y.1 y.2 hne'
    exact Finset.disjoint_left.1 hd (hfc x.1 x.2) (by simp only at hxy; rw [hxy]; exact hfc y.1 y.2)
  rw [Finset.card_attach] at this
  exact_mod_cast this
theorem deletionDistance_le_card {n : ℕ} (F : Finset Pattern) (k : ℕ)
    (hF : AdmissibleFamily F k) (G : SimpleGraph (Fin n)) :
    deletionDistance F G ≤ (edges G).card := by
  classical
  have hfree : Free F (delete G (edges G)) := by
    intro H hH
    constructor
    intro c
    obtain ⟨e, he⟩ := Finset.card_pos.1 (hF H hH).1.2
    induction e using Sym2.ind with
    | h a b =>
    have hab : H.graph.Adj a b := by
      unfold edges at he; simpa using he
    have := c.toHom.map_adj hab
    simp only [delete, SimpleGraph.deleteEdges_adj] at this
    apply this.2
    rw [Finset.mem_coe]
    unfold edges
    rw [SimpleGraph.mem_edgeFinset]
    exact this.1
  unfold deletionDistance
  exact iInf_le_of_le (edges G) (iInf_le_of_le subset_rfl (iInf_le_of_le hfree le_rfl))
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Tree
open scoped ENNReal
section Det
variable {n r : ℕ} (T : SimpleGraph (Fin r)) (ρ : Fin n → Fin r) (H : SimpleGraph (Fin n))
def Ful : ℕ → Fin n → Prop
  | 0, _ => True
  | j + 1, v => ∀ b, T.Adj (ρ v) b → ∃ w, H.Adj v w ∧ ρ w = b ∧ Ful j w
lemma Ful_mono {H H' : SimpleGraph (Fin n)} (hHH : H ≤ H') :
    ∀ (j : ℕ) (v : Fin n), Ful T ρ H j v → Ful T ρ H' j v
  | 0, _, _ => trivial
  | j + 1, v, h => by
      intro b hb
      obtain ⟨w, hw, hρ, hf⟩ := h b hb
      exact ⟨w, hHH hw, hρ, Ful_mono hHH j w hf⟩
noncomputable def wit (j : ℕ) (v : Fin n) (b : Fin r) : Fin n := by
  classical
  exact if h : ∃ w, H.Adj v w ∧ ρ w = b ∧ Ful T ρ H j w then h.choose else v
lemma wit_spec (i : ℕ) (x : Fin n) (b : Fin r) (hx : Ful T ρ H (i + 1) x) (hb : T.Adj (ρ x) b) :
    H.Adj x (wit T ρ H i x b) ∧ ρ (wit T ρ H i x b) = b ∧ Ful T ρ H i (wit T ρ H i x b) := by
  classical
  have h : ∃ w, H.Adj x w ∧ ρ w = b ∧ Ful T ρ H i w := hx b hb
  unfold wit
  rw [dif_pos h]
  exact h.choose_spec
noncomputable def follow : (j : ℕ) → (v : Fin n) → {t a : Fin r} → T.Walk t a → Fin n
  | _, v, _, _, SimpleGraph.Walk.nil => v
  | j, v, _, _, SimpleGraph.Walk.cons (v := b) _ p => follow (j - 1) (wit T ρ H (j - 1) v b) p
lemma follow_spec : ∀ {t a : Fin r} (p : T.Walk t a) (j : ℕ) (v : Fin n), ρ v = t →
    p.length ≤ j → Ful T ρ H j v →
    ρ (follow T ρ H j v p) = a ∧ Ful T ρ H (j - p.length) (follow T ρ H j v p)
  | _, _, SimpleGraph.Walk.nil, j, v, hv, _, hf => by
      simp only [follow, SimpleGraph.Walk.length_nil, Nat.sub_zero]; exact ⟨hv, hf⟩
  | _, _, SimpleGraph.Walk.cons (v := b) hab p, j, v, hv, hl, hf => by
      simp only [SimpleGraph.Walk.length_cons] at hl
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hw := wit_spec T ρ H j' v b hf (hv ▸ hab)
      have := follow_spec p j' (wit T ρ H j' v b) hw.2.1 (by omega) hw.2.2
      simp only [follow, Nat.add_sub_cancel, SimpleGraph.Walk.length_cons]
      refine ⟨this.1, ?_⟩
      have e : j' + 1 - (p.length + 1) = j' - p.length := by omega
      rw [e]; exact this.2
lemma follow_concat : ∀ {t a : Fin r} (p : T.Walk t a) {b : Fin r} (h : T.Adj a b) (j : ℕ)
    (v : Fin n), follow T ρ H j v (p.concat h) =
      wit T ρ H (j - p.length - 1) (follow T ρ H j v p) b
  | _, _, SimpleGraph.Walk.nil, b, h, j, v => by
      simp [SimpleGraph.Walk.concat_nil, follow]
  | _, _, SimpleGraph.Walk.cons (v := c) hc p, b, h, j, v => by
      rw [SimpleGraph.Walk.concat_cons]
      simp only [follow, SimpleGraph.Walk.length_cons]
      rw [follow_concat p h]
      congr 1
      omega
lemma tree_path_edge (hT : T.IsTree) (t0 : Fin r) (P : ∀ a, T.Walk t0 a)
    (hP : ∀ a, (P a).IsPath) (a b : Fin r) (hab : T.Adj a b) :
    P b = (P a).concat hab ∨ P a = (P b).concat hab.symm := by
  classical
  have uniq : ∀ c (q : T.Walk t0 c), q.IsPath → q = P c := fun c q hq =>
    (hT.existsUnique_path t0 c).unique hq (hP c)
  by_cases hb : b ∈ (P a).support
  · by_cases ha : a ∈ (P b).support
    · exfalso
      have h1 : ((P a).takeUntil b hb) = P b := uniq b _ ((hP a).takeUntil hb)
      have h2 : ((P b).takeUntil a ha) = P a := uniq a _ ((hP b).takeUntil ha)
      have l1 := SimpleGraph.Walk.length_takeUntil_lt_length (p := P a) hb hab.ne.symm
      have l2 := SimpleGraph.Walk.length_takeUntil_lt_length (p := P b) ha hab.ne
      rw [h1] at l1; rw [h2] at l2; omega
    · right; exact (uniq a _ ((hP b).concat ha hab.symm)).symm
  · left; exact (uniq b _ ((hP a).concat hb hab)).symm
theorem appearance_of_Ful (hT : T.IsTree) (j : ℕ) (hj : r ≤ j + 1) (u : Fin n)
    (hu : Ful T ρ H j u) : Nonempty (SimpleGraph.Copy T H) := by
  classical
  set t0 := ρ u
  have hex : ∀ a, ∃ q : T.Walk t0 a, q.IsPath := fun a => (hT.existsUnique_path t0 a).exists
  choose P hP using hex
  have hlen : ∀ a, (P a).length ≤ j := fun a => by
    have := (hP a).length_lt; simp at this; omega
  have hspec : ∀ a, ρ (follow T ρ H j u (P a)) = a ∧
      Ful T ρ H (j - (P a).length) (follow T ρ H j u (P a)) := fun a =>
    follow_spec T ρ H (P a) j u rfl (hlen a) hu
  let φ : Fin r → Fin n := fun a => follow T ρ H j u (P a)
  have hadj1 : ∀ a b (hab : T.Adj a b), P b = (P a).concat hab → H.Adj (φ a) (φ b) := by
    intro a b hab he
    have hlb : (P a).length + 1 ≤ j := by
      have := hlen b; rw [he, SimpleGraph.Walk.length_concat] at this; exact this
    have hφb : φ b = wit T ρ H (j - (P a).length - 1) (φ a) b := by
      show follow T ρ H j u (P b) = _
      rw [he, follow_concat]
    have hf := (hspec a).2
    have e : j - (P a).length = (j - (P a).length - 1) + 1 := by omega
    rw [e] at hf
    have := wit_spec T ρ H (j - (P a).length - 1) (φ a) b hf (by rw [(hspec a).1]; exact hab)
    rw [hφb]; exact this.1
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · intro a b hab
    rcases tree_path_edge T hT t0 P hP a b hab with h | h
    · exact hadj1 a b hab h
    · exact (hadj1 b a hab.symm h).symm
  · intro a b he
    exact (hspec a).1.symm.trans ((congrArg ρ he).trans (hspec b).1)
end Det
section Count
variable {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance T G))
lemma copyUnion_adj (x y : Fin n) :
    (copyUnion C).Adj x y ↔ x ≠ y ∧ ∃ c ∈ C, s(x, y) ∈ copyEdges c := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_setOf_eq]
  tauto
lemma copyUnion_adj_of (c : Appearance T G) (hc : c ∈ C) (a b : Fin T.order)
    (hab : T.graph.Adj a b) : (copyUnion C).Adj (c a) (c b) := by
  rw [copyUnion_adj]
  refine ⟨fun h => hab.ne (c.injective h), c, hc, ?_⟩
  rw [mem_copyEdges]
  exact ⟨a, b, hab, rfl⟩
variable {C}
lemma copyUnion_adj_roles (ρ : Fin n → Fin T.order) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a)
    {v w : Fin n} (h : (copyUnion C).Adj v w) :
    ∃ c ∈ C, v = c (ρ v) ∧ w = c (ρ w) ∧ T.graph.Adj (ρ v) (ρ w) := by
  rw [copyUnion_adj] at h
  obtain ⟨_, c, hc, he⟩ := h
  rw [mem_copyEdges] at he
  obtain ⟨a, b, hab, he⟩ := he
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    rw [hρ c hc, hρ c hc]
    exact ⟨c, hc, rfl, rfl, hab⟩
  · subst h1 h2
    rw [hρ c hc, hρ c hc]
    exact ⟨c, hc, rfl, rfl, hab.symm⟩
lemma copy_eq_of_edge (hdis : EdgeDisjoint C) {c c' : Appearance T G} (hc : c ∈ C) (hc' : c' ∈ C)
    {a b a' b' : Fin T.order} (hab : T.graph.Adj a b) (hab' : T.graph.Adj a' b')
    (he : s(c a, c b) = s(c' a', c' b')) : c = c' := by
  by_contra hne
  have hd := hdis c hc c' hc' hne
  have h1 : s(c a, c b) ∈ copyEdges c := (mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩
  have h2 : s(c a, c b) ∈ copyEdges c' := (mem_copyEdges c' _).2 ⟨a', b', hab', he⟩
  exact Finset.disjoint_left.1 hd h1 h2
open Classical in
lemma deg_le_role (hdis : EdgeDisjoint C) (ρ : Fin n → Fin T.order)
    (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ) (hk : (edges T.graph).card ≤ k) (v : Fin n)
    (b : Fin T.order) (hb : T.graph.Adj (ρ v) b) :
    deg (copyUnion C) v ≤
      k * (Finset.univ.filter fun w => (copyUnion C).Adj v w ∧ ρ w = b).card := by
  classical
  set Wb := (Finset.univ.filter fun w => (copyUnion C).Adj v w ∧ ρ w = b)
  set NT := (Finset.univ.filter fun b' => T.graph.Adj (ρ v) b')
  have hNT : NT.card ≤ k := by
    refine le_trans ?_ hk
    unfold edges
    refine Finset.card_le_card_of_injOn (fun b' => s(ρ v, b')) ?_ ?_
    · intro b' hb'
      simp only [NT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb'
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hb'
    · intro x _ y _ hxy
      simp only at hxy
      rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · rw [← h1, h2]
  have hcw : ∀ w, (copyUnion C).Adj v w →
      ∃ c ∈ C, v = c (ρ v) ∧ w = c (ρ w) ∧ T.graph.Adj (ρ v) (ρ w) :=
    fun w h => copyUnion_adj_roles ρ hρ h
  let f : Fin n → Fin n × Fin T.order := fun w =>
    if h : (copyUnion C).Adj v w then ((hcw w h).choose b, ρ w) else (v, ρ v)
  have hf : ∀ w (h : (copyUnion C).Adj v w), f w = ((hcw w h).choose b, ρ w) :=
    fun w h => dif_pos h
  have key : deg (copyUnion C) v ≤ (Wb ×ˢ NT).card := by
    unfold deg
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
      obtain ⟨hC, hv, _, hwa⟩ := (hcw w hw).choose_spec
      rw [hf w hw]
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Wb, NT, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨⟨?_, hρ _ hC b⟩, hwa⟩
      have := copyUnion_adj_of C _ hC (ρ v) b hb
      rwa [← hv] at this
    · intro w hw w' hw' he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
      rw [hf w hw, hf w' hw'] at he
      obtain ⟨hC, hv, hww, _⟩ := (hcw w hw).choose_spec
      obtain ⟨hC', hv', hww', _⟩ := (hcw w' hw').choose_spec
      simp only [Prod.mk.injEq] at he
      have hc : (hcw w hw).choose = (hcw w' hw').choose := by
        refine copy_eq_of_edge hdis hC hC' hb hb ?_
        rw [← hv, ← hv', he.1]
      rw [hww, hww', hc, he.2]
  rw [Finset.card_product] at key
  calc deg (copyUnion C) v ≤ Wb.card * NT.card := key
    _ ≤ Wb.card * k := Nat.mul_le_mul_left _ hNT
    _ = k * Wb.card := Nat.mul_comm _ _
end Count
lemma two_thirds_of (P : ℝ≥0∞) (h : 1 - P ≤ 1/3) (hP : P ≤ 1) : 2/3 ≤ P := by
  have h1 : (1:ℝ≥0∞) ≤ 1/3 + P := tsub_le_iff_right.mp h
  have hP' : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) hP']
  have := (ENNReal.toReal_le_toReal (by norm_num) (by simp [hP'])).2 h1
  rw [ENNReal.toReal_add (by norm_num) hP'] at this
  norm_num at this ⊢
  linarith
lemma one_sub_eq_ofReal (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ≥0∞) - (k:ℝ≥0∞)⁻¹ * 2⁻¹ = ENNReal.ofReal (1 - 1/(2*k)) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num)]
  simp [ENNReal.mul_inv, mul_comm]
lemma real_bound (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (1 - 1/(2*k)) ^ (2 * k * (k + 2)) ≤ 1/3 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := 1 - 1/(2*k) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; have : 1/(2*(k:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hx1 : x ≤ 1 := by rw [hx]; have : 0 ≤ 1/(2*(k:ℝ)) := by positivity
                         linarith
  have hy : (2:ℝ) ≤ (1 + 1/(2*k)) ^ (2 * k) := by
    have := one_add_mul_le_pow (a := 1/(2*(k:ℝ))) (by
      have : 0 ≤ 1/(2*(k:ℝ)) := by positivity
      linarith) (2 * k)
    have e : ((2 * k : ℕ) : ℝ) * (1 / (2 * k)) = 1 := by push_cast; field_simp
    linarith
  have hxy : x * (1 + 1/(2*k)) ≤ 1 := by
    rw [hx]; ring_nf; have : 0 ≤ ((k:ℝ)⁻¹)^2 := by positivity
    nlinarith
  have h2k : x ^ (2 * k) ≤ 1/2 := by
    have hp : x ^ (2 * k) * (1 + 1/(2*k)) ^ (2 * k) ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) hxy
    have hpos : (0:ℝ) < (1 + 1/(2*k)) ^ (2 * k) := by positivity
    have : x ^ (2 * k) * 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hy (by positivity)) hp
    linarith
  have hpow : x ^ (2 * k * (k + 2)) ≤ (1/2) ^ (k + 2) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2k _
  have hk2 : (k:ℝ) ≤ 2 ^ k := by
    have := (Nat.lt_two_pow_self (n := k)).le
    exact_mod_cast this
  calc (k:ℝ) * x ^ (2 * k * (k + 2)) ≤ k * (1/2) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (k / 2 ^ k) / 4 := by rw [pow_add, div_pow, div_pow, one_pow, one_pow]; ring
    _ ≤ 1 / 4 := by
        have : (k:ℝ) / 2 ^ k ≤ 1 := by rw [div_le_one (by positivity)]; exact hk2
        linarith
    _ ≤ 1/3 := by norm_num
lemma ennreal_bound (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ≥0∞) * (1 - (k:ℝ≥0∞)⁻¹ * 2⁻¹) ^ (2 * k * (k + 2)) ≤ 1/3 := by
  rw [one_sub_eq_ofReal k hk, ← ENNReal.ofReal_pow (by
    have : 1/(2*(k:ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal ((k:ℝ) * (1 - 1/(2*k)) ^ (2 * k * (k + 2))) ≤ ENNReal.ofReal (1/3) :=
        ENNReal.ofReal_le_ofReal (real_bound k hk)
    _ = 1/3 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
lemma prob_exists_finset_le {X ι : Type} (μ : PMF X) (s : Finset ι) (P : ι → X → Prop) :
    prob μ (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob μ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty, nonpos_iff_eq_zero]
      unfold prob; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      calc prob μ (fun x => ∃ i ∈ insert a s, P i x)
          ≤ prob μ (fun x => P a x ∨ ∃ i ∈ s, P i x) := by
            apply prob_mono; intro x ⟨i, hi, hp⟩
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact Or.inl hp
            · exact Or.inr ⟨i, hi, hp⟩
        _ ≤ prob μ (P a) + prob μ (fun x => ∃ i ∈ s, P i x) := prob_or_le _ _ _
        _ ≤ _ := add_le_add le_rfl ih
lemma prob_true {X : Type} (μ : PMF X) : prob μ (fun _ => True) = 1 := by
  unfold prob
  exact (μ.toOuterMeasure_apply_eq_one_iff _).2 (fun x _ => trivial)
section Prog
variable {n : ℕ}
def round (ex : Fin n → Prog (Query n) (Reply n) Unit) (v : Fin n) :
    Prog (Query n) (Reply n) Unit :=
  Prog.ask (Query.randomNeighbor v) fun r =>
    match r with
    | Reply.neighbor w => ex w
    | _ => Prog.ret ()
def explore (s : ℕ) : ℕ → Fin n → Prog (Query n) (Reply n) Unit
  | 0, _ => Prog.ret ()
  | j + 1, v => Prog.rep (round (explore s j) v) s
def B (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => s * (B s j + 1)
lemma explore_bounded (s : ℕ) : ∀ (j : ℕ) (v : Fin n), (explore s j v).Bounded (B s j)
  | 0, _ => Prog.Bounded.ret _ _
  | j + 1, v => by
      show (Prog.rep (round (explore s j) v) s).Bounded (s * (B s j + 1))
      refine Prog.Bounded.rep ?_ s
      refine Prog.Bounded.ask _ _ _ fun r => ?_
      cases r with
      | neighbor w => exact explore_bounded s j w
      | _ => exact Prog.Bounded.ret _ _
def prog (s depth : ℕ) (n : ℕ) : Prog (Query n) (Reply n) Unit :=
  Prog.ask Query.randomEdge fun r =>
    match r with
    | Reply.edge u _ => explore s depth u
    | _ => Prog.ret ()
lemma prog_bounded (s depth n : ℕ) : (prog s depth n).Bounded (B s depth + 1) := by
  refine Prog.Bounded.ask _ _ _ fun r => ?_
  cases r with
  | edge u w => exact explore_bounded s depth u
  | _ => exact Prog.Bounded.ret _ _
end Prog
lemma observedEdges_sub_cons {n : ℕ} (x : Query n × Reply n) (t : List (Query n × Reply n)) :
    observedEdges t ⊆ observedEdges (x :: t) := by
  intro e ⟨a, r, hmem, h⟩
  exact ⟨a, r, List.mem_cons_of_mem _ hmem, h⟩
lemma observed_nbr_adj {n : ℕ} (v w : Fin n) (hvw : v ≠ w) (t : List (Query n × Reply n)) :
    (observedGraph ((Query.randomNeighbor v, Reply.neighbor w) :: t)).Adj v w := by
  unfold observedGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨Query.randomNeighbor v, Reply.neighbor w, List.mem_cons_self, Or.inr ⟨v, w, rfl, rfl, rfl⟩⟩, hvw⟩
section Analysis
variable {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance T G))
  (ρ : Fin n → Fin T.order)
def Eb (j : ℕ) (v : Fin n) (b : Fin T.order) (t : List (Query n × Reply n)) : Prop :=
  ∃ w, (observedGraph t).Adj v w ∧ ρ w = b ∧ Ful T.graph ρ (observedGraph t) j w
lemma Eb_mono (j : ℕ) (v : Fin n) (b : Fin T.order) : Prog.MonoEvent (Eb ρ j v b) := by
  intro t₁ t₂ h
  have hle1 : observedGraph t₁ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_left)
  have hle2 : observedGraph t₂ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_right)
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨w, h1, h2, h3⟩
  · exact ⟨w, hle1 h1, h2, Ful_mono _ _ hle1 j w h3⟩
  · exact ⟨w, hle2 h1, h2, Ful_mono _ _ hle2 j w h3⟩
variable {C ρ}
lemma deg_pos_of_adj {H : SimpleGraph (Fin n)} {v w : Fin n} (h : H.Adj v w) : 0 < deg H v := by
  classical
  unfold deg
  exact Finset.card_pos.2 ⟨w, by simp [h]⟩
lemma round_bound (hdis : EdgeDisjoint C) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : (edges T.graph).card ≤ k) (s j : ℕ)
    (IH : ∀ w, 0 < deg (copyUnion C) w →
      2/3 ≤ prob (Prog.run (oracle (copyUnion C)) (explore s j w))
        (fun o => Ful T.graph ρ (observedGraph o.2) j w))
    (v : Fin n) (hv : 0 < deg (copyUnion C) v) (b : Fin T.order) (hb : T.graph.Adj (ρ v) b) :
    (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ prob (Prog.run (oracle (copyUnion C)) (round (explore s j) v))
      (fun o => Eb ρ j v b o.2) := by
  classical
  set G' := copyUnion C
  set Wb := (Finset.univ.filter fun w => G'.Adj v w ∧ ρ w = b)
  have hcount : deg G' v ≤ k * Wb.card := deg_le_role hdis ρ hρ k hk v b hb
  have hWb : 0 < Wb.card := by
    by_contra h0; push Not at h0; simp at h0; rw [h0] at hcount; simp at hcount; omega
  unfold round
  rw [Prog.run_ask, prob_bind]
  have hterm : ∀ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ * (2/3) ≤
      oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Eb ρ j v b o.2) := by
    intro w hw
    simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [oracle_neighbor_apply, if_pos hw.1, prob_map]
    gcongr
    refine le_trans (IH w (deg_pos_of_adj hw.1.symm)) (prob_mono _ fun o ho => ?_)
    refine ⟨w, observed_nbr_adj v w hw.1.ne _, hw.2, ?_⟩
    exact Ful_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) j w ho
  calc (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ Wb.card * ((deg G' v : ℝ≥0∞)⁻¹ * (2/3)) := by
        have h1 : (k:ℝ≥0∞)⁻¹ ≤ Wb.card * (deg G' v : ℝ≥0∞)⁻¹ := by
          rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp; omega) (by simp)]
          calc (k:ℝ≥0∞)⁻¹ * deg G' v ≤ (k:ℝ≥0∞)⁻¹ * (k * Wb.card) := by
                gcongr; exact_mod_cast hcount
            _ = Wb.card := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp; omega) (by simp), one_mul]
        have h2 : (2:ℝ≥0∞)⁻¹ ≤ 2/3 := by
          rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
          rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])]
          rw [ENNReal.toReal_mul]; norm_num
        calc (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ (Wb.card * (deg G' v : ℝ≥0∞)⁻¹) * (2/3) := by gcongr
          _ = _ := by ring
    _ = ∑ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ * (2/3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ Wb, oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Eb ρ j v b o.2) := Finset.sum_le_sum hterm
    _ = ∑ r ∈ Wb.map ⟨Reply.neighbor, fun a b h => by cases h; rfl⟩,
          oracle G' (Query.randomNeighbor v) r *
          prob ((Prog.run (oracle G') (match r with
              | Reply.neighbor w => explore s j w
              | _ => Prog.ret ())).map
            fun o => (o.1, (Query.randomNeighbor v, r) :: o.2)) (fun o => Eb ρ j v b o.2) := by
        rw [Finset.sum_map]; rfl
    _ ≤ _ := ENNReal.sum_le_tsum _
lemma explore_bound (hdis : EdgeDisjoint C) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : (edges T.graph).card ≤ k) :
    ∀ (j : ℕ) (v : Fin n), 0 < deg (copyUnion C) v →
      2/3 ≤ prob (Prog.run (oracle (copyUnion C)) (explore (2 * k * (k + 2)) j v))
        (fun o => Ful T.graph ρ (observedGraph o.2) j v)
  | 0, v, _ => by
      simp only [Ful]
      rw [prob_true]
      rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)]; norm_num
  | j + 1, v, hv => by
      classical
      set s := 2 * k * (k + 2)
      set G' := copyUnion C
      have IH := explore_bound hdis hρ k hk1 hk j
      set NT := (Finset.univ.filter fun b => T.graph.Adj (ρ v) b)
      have hNT : NT.card ≤ k := by
        refine le_trans ?_ hk
        unfold edges
        refine Finset.card_le_card_of_injOn (fun b' => s(ρ v, b')) ?_ ?_
        · intro b' hb'
          simp only [NT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb'
          simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hb'
        · intro x _ y _ hxy
          simp only at hxy
          rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · rw [← h1, h2]
      set c : ℝ≥0∞ := (k:ℝ≥0∞)⁻¹ * 2⁻¹
      have hrep : ∀ b ∈ NT, prob (Prog.run (oracle G') (explore s (j + 1) v))
          (fun o => ¬ Eb ρ j v b o.2) ≤ (1 - c) ^ s := by
        intro b hb
        simp only [NT, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hr := round_bound hdis hρ k hk1 hk s j IH v hv b hb
        have := Prog.prob_rep (oracle G') (Eb ρ j v b) (Eb_mono ρ j v b)
          (round (explore s j) v) c hr s
        show prob (Prog.run (oracle G') (Prog.rep (round (explore s j) v) s)) _ ≤ _
        rw [prob_not]
        have hle : (1 - c) ^ s ≤ 1 := pow_le_one₀ bot_le tsub_le_self
        calc 1 - prob (Prog.run (oracle G') (Prog.rep (round (explore s j) v) s))
              (fun o => Eb ρ j v b o.2) ≤ 1 - (1 - (1 - c) ^ s) := tsub_le_tsub_left this _
          _ = (1 - c) ^ s := ENNReal.sub_sub_cancel ENNReal.one_ne_top hle
      have hfail : prob (Prog.run (oracle G') (explore s (j + 1) v))
          (fun o => ¬ Ful T.graph ρ (observedGraph o.2) (j + 1) v) ≤ 1/3 := by
        calc _ ≤ prob (Prog.run (oracle G') (explore s (j + 1) v))
              (fun o => ∃ b ∈ NT, ¬ Eb ρ j v b o.2) := by
              apply prob_mono; intro o ho
              simp only [Ful, not_forall] at ho
              obtain ⟨b, hb, hno⟩ := ho
              exact ⟨b, by simp [NT, hb], hno⟩
          _ ≤ ∑ b ∈ NT, prob (Prog.run (oracle G') (explore s (j + 1) v))
              (fun o => ¬ Eb ρ j v b o.2) := prob_exists_finset_le _ _ _
          _ ≤ ∑ b ∈ NT, (1 - c) ^ s := Finset.sum_le_sum hrep
          _ = NT.card * (1 - c) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * (1 - c) ^ s := by gcongr
          _ ≤ 1/3 := ennreal_bound k hk1
      rw [prob_not] at hfail
      exact two_thirds_of _ hfail (prob_le_one _ _)
end Analysis
theorem _root_.WeakGraphOracles.OneSided.W8.tree_discovery (k : ℕ) (hk : 1 ≤ k) :
    ∃ (p : ∀ n, Prog (Query n) (Reply n) Unit) (d : ℕ), (∀ n, (p n).Bounded d) ∧
      ∀ (n : ℕ) (T : Pattern), T.graph.IsTree → (edges T.graph).card ≤ k →
        ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)), C.Nonempty →
          EdgeDisjoint C → RolePreserving C →
          (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (p n))
            (fun o => Nonempty (Appearance T (observedGraph o.2))) := by
  refine ⟨fun n => prog (2 * k * (k + 2)) k n, B (2 * k * (k + 2)) k + 1,
    fun n => prog_bounded _ _ _, ?_⟩
  intro n T hT hTk G C hC hdis hrp
  obtain ⟨ρ, hρ⟩ := hrp
  obtain ⟨c0, hc0⟩ := hC
  have hord : (edges T.graph).card + 1 = T.order := by
    classical
    unfold edges
    have := hT.card_edgeFinset
    simpa using this
  by_cases he : (edges T.graph).card = 0
  · have hall : ∀ o : Unit × List (Query n × Reply n),
        Nonempty (Appearance T (observedGraph o.2)) := by
      intro o
      refine ⟨⟨⟨fun a => c0 a, fun {a b} hab => ?_⟩, c0.injective⟩⟩
      exfalso
      have hm : s(a, b) ∈ edges T.graph := by
        classical
        unfold edges
        simp [hab]
      rw [Finset.card_eq_zero.1 he] at hm
      simp at hm
    calc (2 : ℝ≥0∞) / 3 ≤ 1 := by
          rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
      _ = prob (Prog.run (oracle (copyUnion C)) (prog (2 * k * (k + 2)) k n)) (fun _ => True) :=
          (prob_true _).symm
      _ ≤ _ := prob_mono _ fun o _ => hall o
  · 
    have hedge : ∃ a b, T.graph.Adj a b := by
      classical
      obtain ⟨e, he'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero he)
      unfold edges at he'
      induction e using Sym2.ind with
      | h a b => exact ⟨a, b, by simpa using he'⟩
    obtain ⟨a0, b0, hab0⟩ := hedge
    have hG'adj := copyUnion_adj_of C c0 hc0 a0 b0 hab0
    show (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (prog (2 * k * (k + 2)) k n)) _
    unfold prog
    rw [Prog.run_ask]
    apply prob_bind_ge
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := oracle_support _ _ r hr
    cases r with
    | edge u w =>
        have hadj := (h1 u w rfl).2
        rw [prob_map]
        refine le_trans (explore_bound hdis hρ k hk hTk k u (deg_pos_of_adj hadj))
          (prob_mono _ fun o ho => ?_)
        exact appearance_of_Ful T.graph ρ _ hT k (by omega) u
          (Ful_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) k u ho)
    | noEdge =>
        exfalso
        have := (h4 rfl).2
        rw [this] at hG'adj
        exact hG'adj
    | isolated =>
        obtain ⟨v, hv, _⟩ := h3 rfl
        cases hv
    | neighbor w =>
        obtain ⟨v, hv, _⟩ := h2 w rfl
        cases hv
end Tree
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Thm7M
open scoped ENNReal
open WeakGraphOracles.OneSided.W8.Tree
section Comb
variable {r : ℕ} (T : SimpleGraph (Fin r))
open Classical in
noncomputable def Ch (a : Fin r) (p : Option (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter fun b => T.Adj a b ∧ p ≠ some b
lemma mem_Ch {a b : Fin r} {p : Option (Fin r)} : b ∈ Ch T a p ↔ T.Adj a b ∧ p ≠ some b := by
  unfold Ch; simp
open Classical in
noncomputable def R : ℕ → Fin r → Option (Fin r) → Finset (Fin r)
  | 0, _, _ => ∅
  | j + 1, a, p => (Ch T a p).biUnion fun b => insert b (R j b (some a))
lemma mem_R_succ {j : ℕ} {a x : Fin r} {p : Option (Fin r)} :
    x ∈ R T (j + 1) a p ↔ ∃ b ∈ Ch T a p, x ∈ insert b (R T j b (some a)) := by
  simp only [R, Finset.mem_biUnion]
lemma path_of_mem (hT : T.IsAcyclic) (j : ℕ) :
    ∀ (a b : Fin r) (hab : T.Adj a b) (x : Fin r), x ∈ insert b (R T j b (some a)) →
      ∃ q : T.Walk b x, (SimpleGraph.Walk.cons hab q).IsPath := by
  classical
  induction j with
  | zero =>
      intro a b hab x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨.nil, by simp [hab.ne]⟩
      · simp [R] at hx
  | succ j ih =>
      intro a b hab x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨.nil, by simp [hab.ne]⟩
      rw [mem_R_succ] at hx
      obtain ⟨c, hc, hx⟩ := hx
      rw [mem_Ch] at hc
      obtain ⟨q', hq'⟩ := ih b c hc.1 x hx
      refine ⟨.cons hc.1 q', ?_⟩
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hq', fun ha => ?_⟩
      have hP' := hq'.takeUntil ha
      have heq : (SimpleGraph.Walk.cons hc.1 q').takeUntil a ha =
          SimpleGraph.Walk.cons hab.symm .nil := by
        have := (hT.subsingleton_path b a).elim ⟨_, hP'⟩
          ⟨SimpleGraph.Walk.cons hab.symm .nil, by simp [hab.ne.symm]⟩
        exact congrArg Subtype.val this
      have hsp := (SimpleGraph.Walk.cons hc.1 q').take_spec ha
      rw [heq] at hsp
      have := congrArg (fun w => w.getVert 1) hsp
      simp at this
      exact hc.2 (by rw [this])
lemma R_disj (hT : T.IsAcyclic) (j : ℕ) (a : Fin r) (p : Option (Fin r)) :
    (↑(Ch T a p) : Set (Fin r)).PairwiseDisjoint fun b => insert b (R T j b (some a)) := by
  intro b hb b' hb' hne
  simp only [Finset.mem_coe, mem_Ch] at hb hb'
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨q, hq⟩ := path_of_mem T hT j a b hb.1 x hx
  obtain ⟨q', hq'⟩ := path_of_mem T hT j a b' hb'.1 x hx'
  have := (hT.subsingleton_path a x).elim ⟨_, hq⟩ ⟨_, hq'⟩
  have h2 := congrArg (fun w => (Subtype.val w).getVert 1) this
  simp at h2
  exact hne h2
lemma not_mem_R_self (hT : T.IsAcyclic) : ∀ (j : ℕ) (a : Fin r) (p : Option (Fin r)),
    a ∉ R T j a p
  | 0, a, p => by simp [R]
  | j + 1, a, p => by
      intro h
      rw [mem_R_succ] at h
      obtain ⟨b, hb, h⟩ := h
      rw [mem_Ch] at hb
      obtain ⟨q, hq⟩ := path_of_mem T hT j a b hb.1 a h
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      exact hq.2 q.end_mem_support
lemma card_R_succ (hT : T.IsAcyclic) (j : ℕ) (a : Fin r) (p : Option (Fin r)) :
    (R T (j + 1) a p).card = ∑ b ∈ Ch T a p, ((R T j b (some a)).card + 1) := by
  classical
  simp only [R]
  rw [Finset.card_biUnion (R_disj T hT j a p)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_insert_of_notMem (not_mem_R_self T hT j b (some a))]
lemma card_R_le (hT : T.IsAcyclic) (j : ℕ) (a : Fin r) (p : Option (Fin r)) :
    (R T j a p).card ≤ r - 1 := by
  classical
  have hsub : R T j a p ⊆ Finset.univ.erase a := by
    intro x hx
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact not_mem_R_self T hT j x p hx
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  exact this
variable {n : ℕ} (ρ : Fin n → Fin r)
def RF (H : SimpleGraph (Fin n)) : ℕ → Fin n → Option (Fin r) → Prop
  | 0, _, _ => True
  | j + 1, v, p => ∀ b, T.Adj (ρ v) b → p ≠ some b →
      ∃ w, H.Adj v w ∧ ρ w = b ∧ RF H j w (some (ρ v))
lemma RF_mono {H H' : SimpleGraph (Fin n)} (hHH : H ≤ H') :
    ∀ (j : ℕ) (v : Fin n) (p : Option (Fin r)), RF T ρ H j v p → RF T ρ H' j v p
  | 0, _, _, _ => trivial
  | j + 1, v, p, h => by
      intro b hb hpb
      obtain ⟨w, hw, hρ, hf⟩ := h b hb hpb
      exact ⟨w, hHH hw, hρ, RF_mono hHH j w _ hf⟩
lemma RF_succ (H : SimpleGraph (Fin n)) :
    ∀ (j : ℕ) (v : Fin n) (p : Option (Fin r)), RF T ρ H (j + 1) v p → RF T ρ H j v p
  | 0, _, _, _ => trivial
  | j + 1, v, p, h => by
      intro b hb hpb
      obtain ⟨w, hw, hρ, hf⟩ := h b hb hpb
      exact ⟨w, hw, hρ, RF_succ H j w _ hf⟩
lemma RF_anti (H : SimpleGraph (Fin n)) {j j' : ℕ} (hjj : j' ≤ j) (v : Fin n)
    (p : Option (Fin r)) (h : RF T ρ H j v p) : RF T ρ H j' v p := by
  induction hjj generalizing v p with
  | refl => exact h
  | step _ ih => exact ih v p (RF_succ T ρ H _ v p h)
lemma Ful_succ (H : SimpleGraph (Fin n)) :
    ∀ (j : ℕ) (v : Fin n), Ful T ρ H (j + 1) v → Ful T ρ H j v
  | 0, _, _ => trivial
  | j + 1, v, h => by
      intro b hb
      obtain ⟨w, hw, hρ, hf⟩ := h b hb
      exact ⟨w, hw, hρ, Ful_succ H j w hf⟩
lemma Ful_anti (H : SimpleGraph (Fin n)) {j j' : ℕ} (hjj : j' ≤ j) (v : Fin n)
    (h : Ful T ρ H j v) : Ful T ρ H j' v := by
  induction hjj generalizing v with
  | refl => exact h
  | step _ ih => exact ih v (Ful_succ T ρ H _ v h)
lemma Ful_of_RF (H : SimpleGraph (Fin n)) (j : ℕ) : ∀ (v : Fin n) (p : Option (Fin r)),
    RF T ρ H j v p →
    (∀ a, p = some a → ∃ u, H.Adj v u ∧ ρ u = a ∧ Ful T ρ H (j - 1) u) → Ful T ρ H j v := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro v p hRF hPW
    cases j with
    | zero => trivial
    | succ j =>
      intro b hb
      by_cases hpb : p = some b
      · obtain ⟨u, hu, hρu, hFu⟩ := hPW b hpb
        exact ⟨u, hu, hρu, by simpa using hFu⟩
      · obtain ⟨w, hw, hρw, hRFw⟩ := hRF b hb hpb
        refine ⟨w, hw, hρw, ih j (Nat.lt_succ_self j) w (some (ρ v)) hRFw ?_⟩
        intro a ha
        cases ha
        refine ⟨v, hw.symm, rfl, ?_⟩
        rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj; trivial
        · refine ih (j - 1) (by omega) v p (RF_anti T ρ H (by omega) v p hRF) ?_
          intro a ha
          obtain ⟨u, hu, hρu, hFu⟩ := hPW a ha
          exact ⟨u, hu, hρu, Ful_anti T ρ H (by omega) u hFu⟩
end Comb
lemma prob_false' {X : Type} (μ : PMF X) (P : X → Prop) (h : ∀ x, ¬ P x) : prob μ P = 0 := by
  unfold prob
  have : {x | P x} = ∅ := Set.eq_empty_iff_forall_notMem.2 h
  rw [this]; simp
lemma tsum_ind {X : Type} (μ : PMF X) (P : X → Prop) [DecidablePred P] :
    ∑' x, μ x * (if P x then 1 else 0) = prob μ P := by
  unfold prob
  rw [PMF.toOuterMeasure_apply]
  congr 1
  ext x
  by_cases h : P x <;> simp [Set.indicator, h]
theorem rep_first {Q R : Type} (K : Q → PMF R) (E Z : List (Q × R) → Prop)
    (hE : Prog.MonoEvent E) (p : Prog Q R Unit) (c δ : ℝ≥0∞)
    (hZE : prob (Prog.run K p) (fun o => Z o.2 ∧ ¬ E o.2) ≤
      δ * prob (Prog.run K p) (fun o => Z o.2))
    (hc : c ≤ prob (Prog.run K p) (fun o => Z o.2)) :
    ∀ m, prob (Prog.run K (p.rep m)) (fun o => ¬ E o.2) ≤ δ + (1 - c) ^ m
  | 0 => by rw [pow_zero]; exact le_trans (prob_le_one _ _) le_add_self
  | m + 1 => by
      classical
      have ih := rep_first K E Z hE p c δ hZE hc m
      show prob (Prog.run K (p.bind fun _ => p.rep m)) _ ≤ _
      rw [Prog.run_bind, prob_bind]
      set X := δ + (1 - c) ^ m
      have hterm : ∀ o : Unit × List (Q × R),
          prob ((Prog.run K (p.rep m)).map fun o' => (o'.1, o.2 ++ o'.2)) (fun o => ¬ E o.2) ≤
            (if Z o.2 ∧ ¬ E o.2 then 1 else 0) + (if ¬ Z o.2 then 1 else 0) * X := by
        intro o
        rw [prob_map]
        by_cases hEo : E o.2
        · rw [prob_false' _ _ fun x hx => hx (hE _ _ (Or.inl hEo))]
          exact bot_le
        · by_cases hZo : Z o.2
          · simp only [hZo, hEo, not_false_eq_true, and_self, if_true, not_true_eq_false,
              if_false, zero_mul, add_zero]
            exact prob_le_one _ _
          · simp only [hZo, false_and, if_false, not_false_eq_true, if_true, one_mul, zero_add]
            exact le_trans (prob_mono _ fun x hx h' => hx (hE _ _ (Or.inr h'))) ih
      set μ := Prog.run K p
      set P := prob μ (fun o => Z o.2)
      have hP1 : P ≤ 1 := prob_le_one _ _
      calc ∑' o, μ o * prob ((Prog.run K (p.rep m)).map fun o' => (o'.1, o.2 ++ o'.2))
              (fun o => ¬ E o.2)
          ≤ ∑' o, μ o * ((if Z o.2 ∧ ¬ E o.2 then 1 else 0) + (if ¬ Z o.2 then 1 else 0) * X) :=
            ENNReal.tsum_le_tsum fun o => mul_le_mul_right (hterm o) _
        _ = prob μ (fun o => Z o.2 ∧ ¬ E o.2) + prob μ (fun o => ¬ Z o.2) * X := by
            simp_rw [mul_add, ← mul_assoc]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_ind, tsum_ind]
        _ ≤ δ * P + (1 - P) * X := by rw [prob_not]; exact add_le_add hZE le_rfl
        _ = δ * (P + (1 - P)) + (1 - P) * (1 - c) ^ m := by ring
        _ = δ + (1 - P) * (1 - c) ^ m := by rw [add_tsub_cancel_of_le hP1, mul_one]
        _ ≤ δ + (1 - c) * (1 - c) ^ m := by gcongr
        _ = δ + (1 - c) ^ (m + 1) := by rw [pow_succ']
section Analysis
variable {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} {C : Finset (Appearance T G)}
  (ρ : Fin n → Fin T.order)
def Eb (j : ℕ) (v : Fin n) (b : Fin T.order) (t : List (Query n × Reply n)) : Prop :=
  ∃ w, (observedGraph t).Adj v w ∧ ρ w = b ∧ RF T.graph ρ (observedGraph t) j w (some (ρ v))
def Zb (v : Fin n) (b : Fin T.order) (t : List (Query n × Reply n)) : Prop :=
  ∃ w, ρ w = b ∧ ∃ t', t = (Query.randomNeighbor v, Reply.neighbor w) :: t'
lemma Eb_mono (j : ℕ) (v : Fin n) (b : Fin T.order) : Prog.MonoEvent (Eb ρ j v b) := by
  intro t₁ t₂ h
  have hle1 : observedGraph t₁ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_left)
  have hle2 : observedGraph t₂ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_right)
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨w, h1, h2, h3⟩
  · exact ⟨w, hle1 h1, h2, RF_mono _ _ hle1 j w _ h3⟩
  · exact ⟨w, hle2 h1, h2, RF_mono _ _ hle2 j w _ h3⟩
variable {ρ}
lemma round_ZE (s j : ℕ) (v : Fin n) (b : Fin T.order) (δ : ℝ≥0∞)
    (hIH : ∀ w, (copyUnion C).Adj v w → ρ w = b →
      prob (Prog.run (oracle (copyUnion C)) (explore s j w))
        (fun o => ¬ RF T.graph ρ (observedGraph o.2) j w (some (ρ v))) ≤ δ) :
    prob (Prog.run (oracle (copyUnion C)) (Tree.round (explore s j) v))
        (fun o => Zb ρ v b o.2 ∧ ¬ Eb ρ j v b o.2) ≤
      δ * prob (Prog.run (oracle (copyUnion C)) (Tree.round (explore s j) v))
        (fun o => Zb ρ v b o.2) := by
  classical
  unfold Tree.round
  rw [Prog.run_ask, prob_bind, prob_bind, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [prob_map, prob_map]
  cases r with
  | neighbor w =>
      by_cases hK : oracle (copyUnion C) (Query.randomNeighbor v) (Reply.neighbor w) = 0
      · rw [hK]; simp
      have hadj : (copyUnion C).Adj v w := by
        rw [oracle_neighbor_apply] at hK
        by_contra h
        rw [if_neg h] at hK
        exact hK rfl
      by_cases hb : ρ w = b
      · have h1 : prob (Prog.run (oracle (copyUnion C)) (explore s j w))
            (fun o => Zb ρ v b ((Query.randomNeighbor v, Reply.neighbor w) :: o.2)) = 1 := by
          rw [← prob_true (Prog.run (oracle (copyUnion C)) (explore s j w))]
          congr 1
          funext o
          simp only [Zb, List.cons.injEq, Prod.mk.injEq, Reply.neighbor.injEq, true_and,
            eq_iff_iff, iff_true]
          exact ⟨w, hb, o.2, rfl, rfl⟩
        show _ * prob (Prog.run (oracle (copyUnion C)) (explore s j w)) _ ≤
          δ * (_ * prob (Prog.run (oracle (copyUnion C)) (explore s j w)) _)
        rw [h1, mul_one, mul_comm δ]
        gcongr
        refine le_trans (prob_mono _ fun o ho => ?_) (hIH w hadj hb)
        intro hrf
        apply ho.2
        exact ⟨w, observed_nbr_adj v w hadj.ne _, hb,
          RF_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) j w _ hrf⟩
      · rw [prob_false' _ _ fun o ho => ?_]
        · simp
        obtain ⟨w', hw', t', ht'⟩ := ho.1
        simp only [List.cons.injEq, Prod.mk.injEq, Reply.neighbor.injEq, true_and] at ht'
        exact hb (ht'.1 ▸ hw')
  | _ =>
      rw [prob_false' _ _ fun o ho => ?_]
      · simp
      obtain ⟨w', _, t', ht'⟩ := ho.1
      simp at ht'
lemma round_Z (hdis : EdgeDisjoint C) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ)
    (hk : (edges T.graph).card ≤ k) (s j : ℕ) (v : Fin n) (hv : 0 < deg (copyUnion C) v)
    (b : Fin T.order) (hb : T.graph.Adj (ρ v) b) :
    (k:ℝ≥0∞)⁻¹ ≤ prob (Prog.run (oracle (copyUnion C)) (Tree.round (explore s j) v))
      (fun o => Zb ρ v b o.2) := by
  classical
  set G' := copyUnion C
  set Wb := (Finset.univ.filter fun w => G'.Adj v w ∧ ρ w = b)
  have hcount : deg G' v ≤ k * Wb.card := deg_le_role hdis ρ hρ k hk v b hb
  have hk0 : k ≠ 0 := by
    rintro rfl; simp at hcount; omega
  unfold Tree.round
  rw [Prog.run_ask, prob_bind]
  have hterm : ∀ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ ≤
      oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Zb ρ v b o.2) := by
    intro w hw
    simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [oracle_neighbor_apply, if_pos hw.1, prob_map]
    have h1 : prob (Prog.run (oracle G') (explore s j w))
        (fun o => Zb ρ v b ((Query.randomNeighbor v, Reply.neighbor w) :: o.2)) = 1 := by
      rw [← prob_true (Prog.run (oracle G') (explore s j w))]
      congr 1
      funext o
      simp only [Zb, List.cons.injEq, Prod.mk.injEq, Reply.neighbor.injEq, true_and,
        eq_iff_iff, iff_true]
      exact ⟨w, hw.2, o.2, rfl, rfl⟩
    rw [h1, mul_one]
  calc (k:ℝ≥0∞)⁻¹ ≤ Wb.card * (deg G' v : ℝ≥0∞)⁻¹ := by
        rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp; omega) (by simp)]
        calc (k:ℝ≥0∞)⁻¹ * deg G' v ≤ (k:ℝ≥0∞)⁻¹ * (k * Wb.card) := by
              gcongr; exact_mod_cast hcount
          _ = Wb.card := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp; omega) (by simp), one_mul]
    _ = ∑ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ Wb, oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Zb ρ v b o.2) := Finset.sum_le_sum hterm
    _ = ∑ r ∈ Wb.map ⟨Reply.neighbor, fun a b h => by cases h; rfl⟩,
          oracle G' (Query.randomNeighbor v) r *
          prob ((Prog.run (oracle G') (match r with
              | Reply.neighbor w => explore s j w
              | _ => Prog.ret ())).map
            fun o => (o.1, (Query.randomNeighbor v, r) :: o.2)) (fun o => Zb ρ v b o.2) := by
        rw [Finset.sum_map]; rfl
    _ ≤ _ := ENNReal.sum_le_tsum _
theorem fail_bound (hT : T.graph.IsAcyclic) (hdis : EdgeDisjoint C)
    (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ) (hk : (edges T.graph).card ≤ k) (s : ℕ) :
    ∀ (j : ℕ) (v : Fin n) (p : Option (Fin T.order)), 0 < deg (copyUnion C) v →
      prob (Prog.run (oracle (copyUnion C)) (explore s j v))
        (fun o => ¬ RF T.graph ρ (observedGraph o.2) j v p) ≤
        (1 - (k:ℝ≥0∞)⁻¹) ^ s * (R T.graph j (ρ v) p).card
  | 0, v, p, _ => by
      rw [prob_false' _ _ fun o h => h trivial]; exact bot_le
  | j + 1, v, p, hv => by
      classical
      set q : ℝ≥0∞ := (1 - (k:ℝ≥0∞)⁻¹) ^ s
      have hbb : ∀ b ∈ Ch T.graph (ρ v) p,
          prob (Prog.run (oracle (copyUnion C)) (explore s (j + 1) v))
            (fun o => ¬ Eb ρ j v b o.2) ≤ q * (R T.graph j b (some (ρ v))).card + q := by
        intro b hb
        rw [mem_Ch] at hb
        have hIH : ∀ w, (copyUnion C).Adj v w → ρ w = b →
            prob (Prog.run (oracle (copyUnion C)) (explore s j w))
              (fun o => ¬ RF T.graph ρ (observedGraph o.2) j w (some (ρ v))) ≤
              q * (R T.graph j b (some (ρ v))).card := by
          intro w hw hwb
          have := fail_bound hT hdis hρ k hk s j w (some (ρ v)) (deg_pos_of_adj hw.symm)
          rw [hwb] at this
          exact this
        exact rep_first (oracle (copyUnion C)) (Eb ρ j v b) (Zb ρ v b) (Eb_mono ρ j v b)
          (Tree.round (explore s j) v) (k:ℝ≥0∞)⁻¹ _ (round_ZE s j v b _ hIH)
          (round_Z hdis hρ k hk s j v hv b hb.1) s
      calc prob (Prog.run (oracle (copyUnion C)) (explore s (j + 1) v))
            (fun o => ¬ RF T.graph ρ (observedGraph o.2) (j + 1) v p)
          ≤ prob (Prog.run (oracle (copyUnion C)) (explore s (j + 1) v))
            (fun o => ∃ b ∈ Ch T.graph (ρ v) p, ¬ Eb ρ j v b o.2) := by
            apply prob_mono
            intro o ho
            by_contra hcon
            apply ho
            intro b hb hpb
            by_contra hE
            exact hcon ⟨b, (mem_Ch _).2 ⟨hb, hpb⟩, hE⟩
        _ ≤ ∑ b ∈ Ch T.graph (ρ v) p, prob (Prog.run (oracle (copyUnion C)) (explore s (j + 1) v))
            (fun o => ¬ Eb ρ j v b o.2) := prob_exists_finset_le _ _ _
        _ ≤ ∑ b ∈ Ch T.graph (ρ v) p, (q * (R T.graph j b (some (ρ v))).card + q) :=
            Finset.sum_le_sum hbb
        _ = q * (R T.graph (j + 1) (ρ v) p).card := by
            rw [card_R_succ _ hT, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            push_cast; ring
end Analysis
lemma real_bound (k : ℕ) (hk : 1 ≤ k) :
    (1 - 1 / (k:ℝ)) ^ treeSamples k ≤ 1 / (2 * (k:ℝ)) ^ 8 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  set s := treeSamples k
  have hs : 8 * (k:ℝ) * Real.log (2 * k) ≤ s := by
    have := Nat.le_ceil (4 * (2 * (k : ℝ)) * Real.log (2 * (k : ℝ)))
    unfold s treeSamples
    linarith
  have h0 : 0 ≤ 1 - 1 / (k:ℝ) := by
    have : 1 / (k:ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hkR
    linarith
  have h1 : 1 - 1 / (k:ℝ) ≤ Real.exp (-(1 / k)) := by
    have := Real.add_one_le_exp (-(1 / (k:ℝ))); linarith
  calc (1 - 1 / (k:ℝ)) ^ s ≤ Real.exp (-(1 / k)) ^ s := pow_le_pow_left₀ h0 h1 s
    _ = Real.exp (-(s / k)) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ Real.exp (-(8 * Real.log (2 * k))) := by
        apply Real.exp_le_exp.2
        have : 8 * Real.log (2 * k) ≤ s / k := by
          rw [le_div_iff₀ hk0]; linarith
        linarith
    _ = 1 / (2 * (k:ℝ)) ^ 8 := by
        rw [Real.exp_neg, ← Real.exp_log (by positivity : (0:ℝ) < (2 * k) ^ 8),
          Real.log_pow]
        push_cast
        rw [one_div]
lemma ennreal_bound (k : ℕ) (hk : 1 ≤ k) :
    (k:ℝ≥0∞) * (1 - (k:ℝ≥0∞)⁻¹) ^ treeSamples k ≤
      ENNReal.ofReal ((k:ℝ) / (2 * (k:ℝ)) ^ 8) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have e : (1 - (k:ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - 1 / (k:ℝ)) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, one_div,
      ENNReal.ofReal_inv_of_pos hk0, ENNReal.ofReal_natCast]
  have h0 : 0 ≤ 1 - 1 / (k:ℝ) := by
    have : 1 / (k:ℝ) ≤ 1 := by
      rw [div_le_one hk0]; exact_mod_cast hk
    linarith
  rw [e, ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc (k:ℝ) * (1 - 1 / (k:ℝ)) ^ treeSamples k ≤ k * (1 / (2 * (k:ℝ)) ^ 8) :=
        mul_le_mul_of_nonneg_left (real_bound k hk) hk0.le
    _ = (k:ℝ) / (2 * (k:ℝ)) ^ 8 := by ring
lemma small_bound (k : ℕ) (hk : 1 ≤ k) : (k:ℝ) / (2 * (k:ℝ)) ^ 8 ≤ 1 / 3 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)]
  have h8 : (k:ℝ) ≤ (k:ℝ) ^ 8 := by
    calc (k:ℝ) = k ^ 1 := (pow_one _).symm
      _ ≤ k ^ 8 := pow_le_pow_right₀ hkR (by norm_num)
  rw [mul_pow]
  nlinarith
lemma B_le (s : ℕ) : ∀ j, B s j ≤ j * s * (s + 1) ^ j
  | 0 => by simp [B]
  | j + 1 => by
      have ih := B_le s j
      have hP : 1 ≤ (s + 1) ^ j := Nat.one_le_pow _ _ (by omega)
      show s * (B s j + 1) ≤ (j + 1) * s * (s + 1) ^ (j + 1)
      calc s * (B s j + 1) ≤ s * (j * s * (s + 1) ^ j + 1) := by gcongr
        _ ≤ (j + 1) * s * (s + 1) ^ (j + 1) := by
            rw [pow_succ]
            set P := (s + 1) ^ j
            nlinarith [Nat.zero_le (s * P), Nat.zero_le (j * s * P), Nat.zero_le s]
theorem role_preserving_tree_discovery_main (T : Pattern) (hT : T.graph.IsTree)
    (hk : 0 < (edges T.graph).card) :
    ∀ n, ∃ A : Policy n (treeQueryBound (edges T.graph).card), ValidPolicy true A ∧
      ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)),
        C.Nonempty → EdgeDisjoint C → RolePreserving C → copyUnion C = G →
        (1 - (edges T.graph).card /
            ((2 * (edges T.graph).card : ℝ) ^ 8) ≤ discoveryProbability T A G) ∧
        (2 : ℝ) / 3 ≤ discoveryProbability T A G := by
  intro n
  set k := (edges T.graph).card with hkdef
  set s := treeSamples k
  have hb : (Tree.prog s k n).Bounded (treeQueryBound k) := by
    refine (prog_bounded s k n).mono ?_
    show B s k + 1 ≤ 1 + k * s * (s + 1) ^ k
    have := B_le s k
    omega
  refine ⟨tester {T} (Tree.prog s k n) (treeQueryBound k), tester_valid_gen1 _ _ _, ?_⟩
  intro G C hC hdis hrp hG
  rw [← hG]
  obtain ⟨ρ, hρ⟩ := hrp
  obtain ⟨c0, hc0⟩ := hC
  have hord : k + 1 = T.order := by
    classical
    rw [hkdef]
    unfold edges
    have := hT.card_edgeFinset
    simpa using this
  have hdisc : discoveryProbability T (tester {T} (Tree.prog s k n) (treeQueryBound k))
      (copyUnion C) = (prob (Prog.run (oracle (copyUnion C)) (Tree.prog s k n))
        (fun o => Nonempty (Appearance T (observedGraph o.2)))).toReal := by
    unfold discoveryProbability WeakGraphOracles.OneSided.run tester
    rw [Prog.executePolicy_toPolicy _ _ _ _ hb, eventProbability_eq, prob_map]
  have hfail : prob (Prog.run (oracle (copyUnion C)) (Tree.prog s k n))
      (fun o => ¬ Nonempty (Appearance T (observedGraph o.2))) ≤
      ENNReal.ofReal ((k:ℝ) / (2 * (k:ℝ)) ^ 8) := by
    have hedge : ∃ a b, T.graph.Adj a b := by
      classical
      obtain ⟨e, he'⟩ := Finset.card_pos.1 hk
      unfold edges at he'
      induction e using Sym2.ind with
      | h a b => exact ⟨a, b, by simpa using he'⟩
    obtain ⟨a0, b0, hab0⟩ := hedge
    have hG'adj := copyUnion_adj_of C c0 hc0 a0 b0 hab0
    unfold Tree.prog
    rw [Prog.run_ask]
    apply prob_bind_le
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := oracle_support _ _ r hr
    cases r with
    | edge u w =>
        have hadj := (h1 u w rfl).2
        rw [prob_map]
        refine le_trans (prob_mono _ fun o ho => ?_)
          (le_trans (fail_bound hT.isAcyclic hdis hρ k le_rfl s k u none (deg_pos_of_adj hadj))
            ?_)
        · intro hrf
          apply ho
          have hF : Ful T.graph ρ (observedGraph o.2) k u :=
            Ful_of_RF T.graph ρ _ k u none hrf (fun a ha => by cases ha)
          exact appearance_of_Ful T.graph ρ _ hT k (by omega) u
            (Ful_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) k u hF)
        · have hR : ((R T.graph k (ρ u) none).card : ℝ≥0∞) ≤ k := by
            have := card_R_le T.graph hT.isAcyclic k (ρ u) none
            exact_mod_cast (show (R T.graph k (ρ u) none).card ≤ k by omega)
          calc (1 - (k:ℝ≥0∞)⁻¹) ^ s * ((R T.graph k (ρ u) none).card : ℝ≥0∞)
              ≤ (1 - (k:ℝ≥0∞)⁻¹) ^ s * k := by gcongr
            _ = k * (1 - (k:ℝ≥0∞)⁻¹) ^ s := mul_comm _ _
            _ ≤ _ := ennreal_bound k hk
    | noEdge =>
        exfalso
        have := (h4 rfl).2
        rw [this] at hG'adj
        exact hG'adj
    | isolated =>
        obtain ⟨v, hv, _⟩ := h3 rfl
        cases hv
    | neighbor w =>
        obtain ⟨v, hv, _⟩ := h2 w rfl
        cases hv
  set P := prob (Prog.run (oracle (copyUnion C)) (Tree.prog s k n))
    (fun o => Nonempty (Appearance T (observedGraph o.2)))
  have hP1 : P ≤ 1 := prob_le_one _ _
  rw [prob_not] at hfail
  have hsum : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((k:ℝ) / (2 * (k:ℝ)) ^ 8) + P :=
    tsub_le_iff_right.mp hfail
  have hreal : 1 - (k:ℝ) / (2 * (k:ℝ)) ^ 8 ≤ P.toReal := by
    have := (ENNReal.toReal_le_toReal (by simp) (by
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, prob_ne_top _ _⟩)).2 hsum
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (prob_ne_top _ _),
      ENNReal.toReal_ofReal (by positivity)] at this
    simp at this
    linarith
  have hsmall := small_bound k hk
  rw [hdisc]
  refine ⟨hreal, ?_⟩
  linarith
end Thm7M
end W8
end WeakGraphOracles.OneSided
open WeakGraphOracles.OneSided in
theorem solution (T : Pattern) (hT : T.graph.IsTree)
    (hk : 0 < (edges T.graph).card) :
    ∀ n, ∃ A : Policy n (treeQueryBound (edges T.graph).card), ValidPolicy true A ∧
      ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)),
        C.Nonempty → EdgeDisjoint C → RolePreserving C → copyUnion C = G →
        (1 - (edges T.graph).card /
            ((2 * (edges T.graph).card : ℝ) ^ 8) ≤ discoveryProbability T A G) ∧
        (2 : ℝ) / 3 ≤ discoveryProbability T A G :=
  WeakGraphOracles.OneSided.W8.Thm7M.role_preserving_tree_discovery_main T hT hk
