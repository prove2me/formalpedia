-- Prove2me | solution 1 for CityICM.ic_lazy
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:46:37.405223+00:00
-- url     : https://prove2.me/submissions/31228b2c-7ed9-44c0-ade9-2f98da48dd61

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

-- ===== Lazy =====
namespace CityICM

open Classical

set_option linter.unusedSectionVars false

/-- Averaging over the fibres of `g`, all of the same size. -/
lemma fiber_avg {Ω β : Type} (S : Finset Ω) (g : Ω → β) (F : Finset β)
    (ψ : Ω → ℝ) (v : β → ℝ) (hS : S.Nonempty) (hg : ∀ E ∈ S, g E ∈ F)
    (hcard : ∀ y ∈ F, ∀ y' ∈ F,
      (S.filter (fun E => g E = y)).card ≤ (S.filter (fun E => g E = y')).card)
    (hv : ∀ y ∈ F, (S.filter (fun E => g E = y)).Nonempty →
      (∑ E ∈ S.filter (fun E => g E = y), ψ E) / ((S.filter (fun E => g E = y)).card : ℝ)
        = v y) :
    (∑ E ∈ S, ψ E) / (S.card : ℝ) = (∑ y ∈ F, v y) / (F.card : ℝ) := by
  obtain ⟨E0, hE0⟩ := hS
  set m := (S.filter (fun E => g E = g E0)).card with hm
  have hmpos : 0 < m := Finset.card_pos.mpr ⟨E0, by simp [hE0]⟩
  have hall : ∀ y ∈ F, (S.filter (fun E => g E = y)).card = m := fun y hy =>
    le_antisymm (hcard y hy _ (hg E0 hE0)) (hcard _ (hg E0 hE0) y hy)
  have h1 : ∑ E ∈ S, ψ E = ∑ y ∈ F, ∑ E ∈ S.filter (fun E => g E = y), ψ E :=
    (Finset.sum_fiberwise_of_maps_to hg ψ).symm
  have h2 : S.card = F.card * m := by
    rw [Finset.card_eq_sum_card_fiberwise hg, Finset.sum_congr rfl hall]
    simp
  have h3 : ∀ y ∈ F, ∑ E ∈ S.filter (fun E => g E = y), ψ E = (m : ℝ) * v y := by
    intro y hy
    have hne : (S.filter (fun E => g E = y)).Nonempty := by
      rw [← Finset.card_pos, hall y hy]; exact hmpos
    have := hv y hy hne
    rw [hall y hy] at this
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp at this
    linarith
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨_, hg E0 hE0⟩
  rw [h1, Finset.sum_congr rfl h3, ← Finset.mul_sum, h2]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hF0 : (F.card : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

section

variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]

/-- Ciphers consistent with the table `T`. -/
noncomputable def cons (T : List (K × B × B)) : Finset (Cipher K B) :=
  Finset.univ.filter (fun E => ∀ t ∈ T, E t.1 t.2.1 = t.2.2)

lemma mem_cons {T : List (K × B × B)} {E : Cipher K B} :
    E ∈ cons T ↔ ∀ t ∈ T, E t.1 t.2.1 = t.2.2 := by simp [cons]

lemma cons_filter_fwd (T : List (K × B × B)) (k : K) (x y : B)
    [DecidablePred fun E : Cipher K B => E k x = y] :
    (cons T).filter (fun E : Cipher K B => E k x = y) = cons ((k, x, y) :: T) := by
  ext E; simp [mem_cons, and_comm]

lemma cons_filter_inv (T : List (K × B × B)) (k : K) (x y : B)
    [DecidablePred fun E : Cipher K B => (E k).symm y = x] :
    (cons T).filter (fun E : Cipher K B => (E k).symm y = x) = cons ((k, x, y) :: T) := by
  ext E; simp only [Finset.mem_filter, mem_cons, List.mem_cons, forall_eq_or_imp]
  rw [Equiv.symm_apply_eq]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩

lemma card_cons_fwd (T : List (K × B × B)) (k : K) (x y y' : B)
    (hy : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y)) (hy' : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y')) :
    (cons ((k, x, y) :: T)).card ≤ (cons ((k, x, y') :: T)).card := by
  apply Finset.card_le_card_of_injOn
    (fun E : Cipher K B => Function.update E k (Equiv.swap y y' * E k))
  · intro E hE
    have hE := mem_cons.mp (Finset.mem_coe.mp hE)
    refine Finset.mem_coe.mpr (mem_cons.mpr ?_)
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · have := hE (k, x, y) (by simp)
      simp only at this
      simp [this]
    · by_cases hk : t.1 = k
      · have h1 : t.2.2 ≠ y := fun h => hy t ht ⟨hk, h⟩
        have h2 : t.2.2 ≠ y' := fun h => hy' t ht ⟨hk, h⟩
        have := hE t (by simp [ht])
        rw [hk] at this ⊢
        simp [this, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · have := hE t (by simp [ht])
        simp [Function.update_of_ne hk, this]
  · intro E _ E' _ h
    simp only at h
    funext j
    by_cases hj : j = k
    · subst hj
      have := congrFun h j
      simp only [Function.update_self] at this
      exact mul_left_cancel this
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this

lemma card_cons_inv (T : List (K × B × B)) (k : K) (x x' y : B)
    (hx : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x)) (hx' : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x')) :
    (cons ((k, x, y) :: T)).card ≤ (cons ((k, x', y) :: T)).card := by
  apply Finset.card_le_card_of_injOn
    (fun E : Cipher K B => Function.update E k (E k * Equiv.swap x x'))
  · intro E hE
    have hE := mem_cons.mp (Finset.mem_coe.mp hE)
    refine Finset.mem_coe.mpr (mem_cons.mpr ?_)
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · have := hE (k, x, y) (by simp)
      simp only at this
      simp [this]
    · by_cases hk : t.1 = k
      · have h1 : t.2.1 ≠ x := fun h => hx t ht ⟨hk, h⟩
        have h2 : t.2.1 ≠ x' := fun h => hx' t ht ⟨hk, h⟩
        have := hE t (by simp [ht])
        rw [hk] at this ⊢
        simp [this, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · have := hE t (by simp [ht])
        simp [Function.update_of_ne hk, this]
  · intro E _ E' _ h
    simp only at h
    funext j
    by_cases hj : j = k
    · subst hj
      have := congrFun h j
      simp only [Function.update_self] at this
      exact mul_right_cancel this
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this

lemma lazyExp_ret {α : Type} (φ : α → ℝ) (a : α) (T : List (K × B × B)) :
    lazyExp φ (.ret a : OComp (Query K B) B α) T = φ a := by
  rw [lazyExp]

lemma lazyExp_fwd_some {α : Type} (φ : α → ℝ) (k : K) (x : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B)) (t : K × B × B)
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) = some t) :
    lazyExp φ (.query (.inl (k, x)) cont) T = lazyExp φ (cont t.2.2) T := by
  rw [lazyExp, h]

lemma lazyExp_fwd_none {α : Type} (φ : α → ℝ) (k : K) (x : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B))
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) = none) :
    lazyExp φ (.query (.inl (k, x)) cont) T =
      (∑ y ∈ Finset.univ.filter (fun y : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y)),
        lazyExp φ (cont y) ((k, x, y) :: T)) /
      ((Finset.univ.filter (fun y : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y))).card : ℝ) := by
  rw [lazyExp, h]
  congr! 

lemma lazyExp_inv_some {α : Type} (φ : α → ℝ) (k : K) (y : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B)) (t : K × B × B)
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) = some t) :
    lazyExp φ (.query (.inr (k, y)) cont) T = lazyExp φ (cont t.2.1) T := by
  rw [lazyExp, h]

lemma lazyExp_inv_none {α : Type} (φ : α → ℝ) (k : K) (y : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B))
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) = none) :
    lazyExp φ (.query (.inr (k, y)) cont) T =
      (∑ x ∈ Finset.univ.filter (fun x : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x)),
        lazyExp φ (cont x) ((k, x, y) :: T)) /
      ((Finset.univ.filter (fun x : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x))).card : ℝ) := by
  rw [lazyExp, h]
  congr!

lemma lazy_gen {α : Type} (φ : α → ℝ) (c : OComp (Query K B) B α) :
    ∀ T : List (K × B × B), (cons T).Nonempty →
      (∑ E ∈ cons T, φ (c.eval (icO E))) / ((cons T).card : ℝ) = lazyExp φ c T := by
  induction c with
  | ret a =>
    intro T hT
    have : ((cons T).card : ℝ) ≠ 0 := by
      have := Finset.card_pos.mpr hT; positivity
    simp only [OComp.eval, lazyExp_ret, Finset.sum_const, nsmul_eq_mul]
    field_simp
  | query qu cont ih =>
    intro T hT
    rcases qu with ⟨k, x⟩ | ⟨k, y⟩
    · cases hf : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) with
      | some t =>
        rw [lazyExp_fwd_some φ k x cont T t hf, ← ih t.2.2 T hT]
        have hp := List.find?_some hf
        have hm := List.mem_of_find?_eq_some hf
        simp only [decide_eq_true_eq] at hp
        congr 1
        apply Finset.sum_congr rfl
        intro E hE
        have := mem_cons.mp hE t hm
        rw [hp.1, hp.2] at this
        simp [OComp.eval, icO, this]
      | none =>
        rw [lazyExp_fwd_none φ k x cont T hf]
        have hnone : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x) := by
          have := List.find?_eq_none.mp hf
          simpa using this
        apply fiber_avg (cons T) (fun E => E k x) _ _ _ hT
        · intro E hE
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro t ht ⟨h1, h2⟩
          have := mem_cons.mp hE t ht
          rw [h1, h2] at this
          exact hnone t ht ⟨h1, (E k).injective this⟩
        · intro y hy y' hy'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
          rw [cons_filter_fwd, cons_filter_fwd]
          exact card_cons_fwd T k x y y' hy hy'
        · intro y hy hne
          rw [cons_filter_fwd] at hne ⊢
          rw [← ih y _ hne]
          congr 1
          apply Finset.sum_congr rfl
          intro E hE
          have := mem_cons.mp hE (k, x, y) (by simp)
          simp only at this
          simp [OComp.eval, icO, this]
    · cases hf : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) with
      | some t =>
        rw [lazyExp_inv_some φ k y cont T t hf, ← ih t.2.1 T hT]
        have hp := List.find?_some hf
        have hm := List.mem_of_find?_eq_some hf
        simp only [decide_eq_true_eq] at hp
        congr 1
        apply Finset.sum_congr rfl
        intro E hE
        have := mem_cons.mp hE t hm
        rw [hp.1, hp.2] at this
        simp [OComp.eval, icO, ← this]
      | none =>
        rw [lazyExp_inv_none φ k y cont T hf]
        have hnone : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y) := by
          have := List.find?_eq_none.mp hf
          simpa using this
        apply fiber_avg (cons T) (fun E => (E k).symm y) _ _ _ hT
        · intro E hE
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro t ht ⟨h1, h2⟩
          have := mem_cons.mp hE t ht
          rw [h1, h2] at this
          simp only [Equiv.apply_symm_apply] at this
          exact hnone t ht ⟨h1, this.symm⟩
        · intro x hx x' hx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
          rw [cons_filter_inv, cons_filter_inv]
          exact card_cons_inv T k x x' y hx hx'
        · intro x hx hne
          rw [cons_filter_inv] at hne ⊢
          rw [← ih x _ hne]
          congr 1
          apply Finset.sum_congr rfl
          intro E hE
          have := mem_cons.mp hE (k, x, y) (by simp)
          simp only at this
          simp [OComp.eval, icO, ← this]

theorem ic_lazy_proof {α : Type} (c : OComp (Query K B) B α) (φ : α → ℝ) :
    (∑ E : Cipher K B, φ (c.eval (icO E))) / (Fintype.card (Cipher K B) : ℝ) =
      lazyExp φ c [] := by
  have h : (cons ([] : List (K × B × B))) = (Finset.univ : Finset (Cipher K B)) := by
    ext E; simp [mem_cons]
  have := lazy_gen φ c [] (by rw [h]; exact ⟨fun _ => 1, Finset.mem_univ _⟩)
  rw [h] at this
  rw [← this, Finset.card_univ]

end

end CityICM

open CityICM in
theorem solution {K B α : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    (c : OComp (Query K B) B α) (φ : α → ℝ) :
    (∑ E : Cipher K B, φ (c.eval (icO E))) / (Fintype.card (Cipher K B) : ℝ) =
      lazyExp φ c [] :=
  CityICM.ic_lazy_proof c φ
