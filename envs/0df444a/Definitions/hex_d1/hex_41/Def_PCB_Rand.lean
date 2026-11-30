-- Prove2me | Definitions.hex_d1.hex_41.Def_PCB_Rand
-- name    : PCB_Rand
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:01:21.411832+00:00
-- url     : https://prove2.me/theorems/d141cb62-a6fd-5425-af4c-2e0e49ce9b17
-- title:
--   Fair-coin probability trees
-- statement:
--   A finite **fair-coin probability tree** $\mathrm{Rand}\,\alpha$ is either a leaf carrying a value of type $\alpha$ or a binary node that branches on one fair coin flip. This file develops expectation $\mathbb E_t[f]$, probability $\Pr_t[E]$, membership of leaves, monadic bind, and the bridge lemma `card_eval_eq`, which identifies the probability of an event in a tree of depth at most $T$ with the fraction of length-$T$ coin tapes on which a run lands in the event.
--
--   It is the probability layer used to reason about randomized coin programs on the word RAM.
-- source:
--   R. Pratt, Breaking the 2^n barrier for graph k-coloring (STOC 2027 submission #690), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/690.pdf, Theorem 1.2 (p. 1) and the remark on p. 2 that the ETH disproof of [Ope] gives k-coloring in 2^{o(n)} time; OpenAI SubexponentialSAT statement `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`.

import Mathlib

/-!
# Finite fair-coin decision trees

`Rand α` is a finite binary decision tree whose internal nodes read one fair coin.
It is the probabilistic semantics of structured coin programs.
-/

namespace PCB

inductive Rand (α : Type) where
  | ret : α → Rand α
  | flip : (Bool → Rand α) → Rand α

namespace Rand

variable {α β γ : Type}

def bind : Rand α → (α → Rand β) → Rand β
  | ret a, f => f a
  | flip g, f => flip fun b => bind (g b) f

def map (f : α → β) (t : Rand α) : Rand β := bind t (fun a => ret (f a))

/-- Membership in the set of leaves. -/
def Mem : Rand α → α → Prop
  | ret a, x => x = a
  | flip g, x => Mem (g false) x ∨ Mem (g true) x

/-- Expectation of a real function under fair coins. -/
noncomputable def expect : Rand α → (α → ℝ) → ℝ
  | ret a, f => f a
  | flip g, f => (expect (g false) f + expect (g true) f) / 2

noncomputable def prob (t : Rand α) (E : α → Prop) : ℝ := by
  classical exact expect t (fun a => if E a then 1 else 0)

def depth : Rand α → ℕ
  | ret _ => 0
  | flip g => max (depth (g false)) (depth (g true)) + 1

/-- Follow a tape; returns the leaf and the number of bits read. -/
def eval : Rand α → (ℕ → Bool) → α × ℕ
  | ret a, _ => (a, 0)
  | flip g, tape =>
      let r := eval (g (tape 0)) (fun i => tape (i + 1))
      (r.1, r.2 + 1)

@[simp] theorem bind_ret (a : α) (f : α → Rand β) : (ret a).bind f = f a := rfl
@[simp] theorem bind_flip (g : Bool → Rand α) (f : α → Rand β) :
    (flip g).bind f = flip fun b => (g b).bind f := rfl

@[simp] theorem mem_ret (a x : α) : (ret a).Mem x ↔ x = a := Iff.rfl
@[simp] theorem mem_flip (g : Bool → Rand α) (x : α) :
    (flip g).Mem x ↔ (g false).Mem x ∨ (g true).Mem x := Iff.rfl

theorem bind_assoc (t : Rand α) (f : α → Rand β) (g : β → Rand γ) :
    (t.bind f).bind g = t.bind (fun a => (f a).bind g) := by
  induction t with
  | ret a => rfl
  | flip h ih => simp only [bind_flip]; congr 1; funext b; exact ih b

@[simp] theorem bind_ret_right (t : Rand α) : t.bind ret = t := by
  induction t with
  | ret a => rfl
  | flip h ih => simp only [bind_flip]; congr 1; funext b; exact ih b

theorem mem_bind {t : Rand α} {f : α → Rand β} {y : β} :
    (t.bind f).Mem y ↔ ∃ a, t.Mem a ∧ (f a).Mem y := by
  induction t with
  | ret a => simp
  | flip h ih =>
    simp only [bind_flip, mem_flip, ih]
    constructor
    · rintro (⟨a, ha, hy⟩ | ⟨a, ha, hy⟩)
      · exact ⟨a, Or.inl ha, hy⟩
      · exact ⟨a, Or.inr ha, hy⟩
    · rintro ⟨a, (ha | ha), hy⟩
      · exact Or.inl ⟨a, ha, hy⟩
      · exact Or.inr ⟨a, ha, hy⟩

theorem mem_map {t : Rand α} {f : α → β} {y : β} :
    (t.map f).Mem y ↔ ∃ a, t.Mem a ∧ y = f a := by
  simp [map, mem_bind]

theorem bind_congr {t : Rand α} {f g : α → Rand β} (h : ∀ a, t.Mem a → f a = g a) :
    t.bind f = t.bind g := by
  induction t with
  | ret a => exact h a rfl
  | flip k ih =>
    simp only [bind_flip]; congr 1; funext b
    cases b
    · exact ih false (fun a ha => h a (Or.inl ha))
    · exact ih true (fun a ha => h a (Or.inr ha))

@[simp] theorem expect_ret (a : α) (f : α → ℝ) : (ret a).expect f = f a := rfl
@[simp] theorem expect_flip (g : Bool → Rand α) (f : α → ℝ) :
    (flip g).expect f = ((g false).expect f + (g true).expect f) / 2 := rfl

theorem expect_bind (t : Rand α) (f : α → Rand β) (h : β → ℝ) :
    (t.bind f).expect h = t.expect (fun a => (f a).expect h) := by
  induction t with
  | ret a => rfl
  | flip g ih => simp only [bind_flip, expect_flip, ih]

theorem expect_map (t : Rand α) (f : α → β) (h : β → ℝ) :
    (t.map f).expect h = t.expect (fun a => h (f a)) := by
  simp [map, expect_bind]

theorem expect_congr {t : Rand α} {f g : α → ℝ} (h : ∀ a, t.Mem a → f a = g a) :
    t.expect f = t.expect g := by
  induction t with
  | ret a => exact h a rfl
  | flip k ih =>
    simp only [expect_flip]
    rw [ih false (fun a ha => h a (Or.inl ha)), ih true (fun a ha => h a (Or.inr ha))]

theorem expect_mono {t : Rand α} {f g : α → ℝ} (h : ∀ a, t.Mem a → f a ≤ g a) :
    t.expect f ≤ t.expect g := by
  induction t with
  | ret a => exact h a rfl
  | flip k ih =>
    simp only [expect_flip]
    have h1 := ih false (fun a ha => h a (Or.inl ha))
    have h2 := ih true (fun a ha => h a (Or.inr ha))
    linarith

theorem expect_const (t : Rand α) (c : ℝ) : t.expect (fun _ => c) = c := by
  induction t with
  | ret a => rfl
  | flip k ih => simp only [expect_flip, ih]; ring

theorem le_expect_of_le {t : Rand α} {f : α → ℝ} {c : ℝ} (h : ∀ a, t.Mem a → c ≤ f a) :
    c ≤ t.expect f := by
  have := expect_mono (t := t) (f := fun _ => c) (g := f) h
  rwa [expect_const] at this

theorem expect_le_of_le {t : Rand α} {f : α → ℝ} {c : ℝ} (h : ∀ a, t.Mem a → f a ≤ c) :
    t.expect f ≤ c := by
  have := expect_mono (t := t) (f := f) (g := fun _ => c) h
  rwa [expect_const] at this

theorem expect_add (t : Rand α) (f g : α → ℝ) :
    t.expect (fun a => f a + g a) = t.expect f + t.expect g := by
  induction t with
  | ret a => rfl
  | flip k ih => simp only [expect_flip, ih]; ring

theorem expect_smul (t : Rand α) (c : ℝ) (f : α → ℝ) :
    t.expect (fun a => c * f a) = c * t.expect f := by
  induction t with
  | ret a => rfl
  | flip k ih => simp only [expect_flip, ih]; ring

theorem expect_sub (t : Rand α) (f g : α → ℝ) :
    t.expect (fun a => f a - g a) = t.expect f - t.expect g := by
  induction t with
  | ret a => rfl
  | flip k ih => simp only [expect_flip, ih]; ring

theorem prob_def (t : Rand α) (E : α → Prop) [DecidablePred E] :
    t.prob E = t.expect (fun a => if E a then 1 else 0) := by
  unfold prob; congr; funext a; congr

theorem prob_nonneg (t : Rand α) (E : α → Prop) : 0 ≤ t.prob E := by
  classical
  rw [prob_def]; apply le_expect_of_le; intro a _; split_ifs <;> norm_num

theorem prob_le_one (t : Rand α) (E : α → Prop) : t.prob E ≤ 1 := by
  classical
  rw [prob_def]; apply expect_le_of_le; intro a _; split_ifs <;> norm_num

theorem prob_mono {t : Rand α} {E F : α → Prop} (h : ∀ a, t.Mem a → E a → F a) :
    t.prob E ≤ t.prob F := by
  classical
  rw [prob_def, prob_def]; apply expect_mono; intro a ha
  by_cases hE : E a
  · simp [hE, h a ha hE]
  · simp only [hE, if_false]; split_ifs <;> norm_num

theorem prob_bind (t : Rand α) (f : α → Rand β) (E : β → Prop) :
    (t.bind f).prob E = t.expect (fun a => (f a).prob E) := by
  classical
  simp only [prob_def, expect_bind]

theorem prob_eq_one {t : Rand α} {E : α → Prop} (h : ∀ a, t.Mem a → E a) : t.prob E = 1 := by
  classical
  rw [prob_def]
  calc t.expect (fun a => if E a then (1:ℝ) else 0) = t.expect (fun _ => (1:ℝ)) :=
        expect_congr (fun a ha => by simp [h a ha])
    _ = 1 := expect_const _ _

theorem prob_ret (a : α) (E : α → Prop) [Decidable (E a)] :
    (ret a).prob E = if E a then 1 else 0 := by
  unfold prob; simp only [expect_ret]; congr

theorem prob_flip (g : Bool → Rand α) (E : α → Prop) :
    (flip g).prob E = ((g false).prob E + (g true).prob E) / 2 := by
  classical simp only [prob_def, expect_flip]

/-! ## Evaluation along a tape -/

theorem eval_mem (t : Rand α) (tape : ℕ → Bool) : t.Mem (t.eval tape).1 := by
  induction t generalizing tape with
  | ret a => rfl
  | flip g ih =>
    simp only [eval, mem_flip]
    cases h : tape 0
    · left; exact ih false _
    · right; exact ih true _

theorem eval_used_le_depth (t : Rand α) (tape : ℕ → Bool) : (t.eval tape).2 ≤ t.depth := by
  induction t generalizing tape with
  | ret a => simp [eval, depth]
  | flip g ih =>
    simp only [eval, depth]
    have := ih (tape 0) (fun i => tape (i + 1))
    have hd : (g (tape 0)).depth ≤ max (g false).depth (g true).depth := by
      cases tape 0 <;> simp
    omega

theorem eval_bind (t : Rand α) (f : α → Rand β) (tape : ℕ → Bool) :
    (t.bind f).eval tape =
      Prod.mk ((f (t.eval tape).1).eval (fun i => tape ((t.eval tape).2 + i))).1
        ((t.eval tape).2 + ((f (t.eval tape).1).eval (fun i => tape ((t.eval tape).2 + i))).2) := by
  induction t generalizing tape with
  | ret a => simp [eval]
  | flip g ih =>
    simp only [bind_flip, eval]
    rw [ih]
    have e : ∀ m : ℕ, (fun i => tape (m + i + 1)) = (fun i => tape (m + 1 + i)) :=
      fun m => funext fun i => by rw [Nat.add_right_comm]
    simp only [e]
    ext <;> simp <;> omega

theorem eval_map (t : Rand α) (f : α → β) (tape : ℕ → Bool) :
    (t.map f).eval tape = (f (t.eval tape).1, (t.eval tape).2) := by
  simp [map, eval_bind, eval]

/-- Tapes agreeing on the first `depth` bits give the same evaluation. -/
theorem eval_congr (t : Rand α) (tape tape' : ℕ → Bool) (h : ∀ i < t.depth, tape i = tape' i) :
    t.eval tape = t.eval tape' := by
  induction t generalizing tape tape' with
  | ret a => rfl
  | flip g ih =>
    simp only [depth] at h
    simp only [eval]
    have h0 : tape 0 = tape' 0 := h 0 (by omega)
    rw [h0]
    rw [ih (tape' 0) (fun i => tape (i + 1)) (fun i => tape' (i + 1))]
    intro i hi
    apply h (i + 1)
    have hd : (g (tape' 0)).depth ≤ max (g false).depth (g true).depth := by
      cases tape' 0 <;> simp
    omega

/-- The bridge: counting tapes of length `T ≥ depth` computes the probability. -/
theorem card_eval_eq (t : Rand α) (E : α → Prop) [DecidablePred E] (T : ℕ) (hT : t.depth ≤ T) :
    ((Finset.univ.filter fun bits : Fin T → Bool =>
        E (t.eval (fun j => if h : j < T then bits ⟨j, h⟩ else false)).1).card : ℝ) =
      t.prob E * 2 ^ T := by
  induction t generalizing T with
  | ret a =>
    show ((Finset.univ.filter fun bits : Fin T → Bool => E a).card : ℝ) = _
    rw [prob_ret]
    by_cases hE : E a
    · simp [hE, Finset.card_univ]
    · simp [hE]
  | flip g ih =>
    simp only [depth] at hT
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    have h0 : (g false).depth ≤ T' := by omega
    have h1 : (g true).depth ≤ T' := by omega
    rw [prob_flip]
    have hcons : ∀ (b0 : Bool) (b' : Fin T' → Bool),
        ((flip g).eval (fun j => if h : j < T' + 1 then
            (Fin.cons b0 b' : Fin (T' + 1) → Bool) ⟨j, h⟩ else false)).1 =
          ((g b0).eval (fun j => if h : j < T' then b' ⟨j, h⟩ else false)).1 := by
      intro b0 b'
      simp only [eval]
      have e1 : (if h : 0 < T' + 1 then (Fin.cons b0 b' : Fin (T' + 1) → Bool) ⟨0, h⟩ else false)
          = b0 := by simp
      have e2 : (fun i => if h : i + 1 < T' + 1 then (Fin.cons b0 b' : Fin (T' + 1) → Bool)
            ⟨i + 1, h⟩ else false) =
          (fun j => if h : j < T' then b' ⟨j, h⟩ else false) := by
        funext j
        by_cases hj : j < T'
        · simp only [hj, show j + 1 < T' + 1 by omega, dif_pos]
          exact Fin.cons_succ (α := fun _ => Bool) b0 b' ⟨j, hj⟩
        · simp [hj, show ¬ (j + 1 < T' + 1) by omega]
      rw [e1, e2]
    rw [Finset.card_filter, ← Equiv.sum_comp (Fin.consEquiv fun _ => Bool), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, hcons, Fintype.sum_bool]
    rw [← Finset.card_filter, ← Finset.card_filter]
    push_cast
    rw [ih false T' h0, ih true T' h1]
    ring

end Rand

end PCB


