-- Prove2me | Definitions.hex_9f.hex_0a.Def_P06_CharTwoMatchingModel
-- name    : P06_CharTwoMatchingModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:13:57.462415+00:00
-- url     : https://prove2.me/theorems/9f0a4486-c326-531c-b741-5aa9ff1eca0e
-- title:
--   Finite matchings and involutions for characteristic-two determinants
-- statement:
--   A finite matching is represented by a symmetric, fixed-point-free partial mate function. It determines an involutive permutation by swapping matched vertices and fixing unmatched vertices. The model includes the finite matching-involution bijection and the cancellation of non-involutive permutation pairs.
-- source:
--   P06 research archive, affine-norm determinant component; standard matching expansion, no originality claim.

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace P06CharTwoMatching

theorem finite_involution_cancels {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (hchar : ∀ x : R, x + x = 0)
    (s : Finset α) (g : (a : α) → a ∈ s → α) (w : α → R)
    (hw : ∀ a ha, w a = w (g a ha))
    (hfixed : ∀ a ha, g a ha ≠ a)
    (hmem : ∀ a ha, g a ha ∈ s)
    (hinv : ∀ a ha, g (g a ha) (hmem a ha) = a) :
    ∑ a ∈ s, w a = 0 := by
  exact Finset.sum_involution (g := g) (f := w)
    (hg₁ := fun a ha => by
      rw [← hw a ha]
      exact hchar (w a))
    (hg₃ := fun a ha _ => hfixed a ha)
    (g_mem := hmem) (hg₄ := hinv)

theorem char_two_neg_one_eq_one {R : Type} [Ring R]
    (hchar : ∀ x : R, x + x = 0) : (-1 : R) = 1 := by
  exact ((eq_neg_iff_add_eq_zero).2 (hchar 1)).symm

theorem char_two_sign_eq_one {R : Type} [Ring R]
    (hchar : ∀ x : R, x + x = 0) (ε : R)
    (hε : ε = 1 ∨ ε = -1) : ε = 1 := by
  rcases hε with h | h
  · exact h
  · rw [h, char_two_neg_one_eq_one hchar]

theorem symmetric_perm_weight_inverse {α R : Type} [Fintype α] [CommMonoid R]
    (M : α → α → R) (hsym : ∀ i j, M i j = M j i)
    (σ : Equiv.Perm α) :
    (∏ i, M i (σ i)) = ∏ i, M i (σ.symm i) := by
  calc
    (∏ i, M i (σ i)) = ∏ i, M (σ.symm i) i := by
      simpa using (Equiv.prod_comp σ (fun j => M (σ.symm j) j))
    _ = ∏ i, M i (σ.symm i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hsym (σ.symm i) i

theorem noninvolutive_symmetric_perm_sum_zero {α R : Type} [Fintype α]
    [Fintype (Equiv.Perm α)] [DecidableEq (Equiv.Perm α)] [CommSemiring R]
    (hchar : ∀ x : R, x + x = 0) (M : α → α → R) (hsym : ∀ i j, M i j = M j i) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => σ ≠ σ.symm),
      ∏ i, M i (σ i) = 0 := by
  classical
  let s : Finset (Equiv.Perm α) := Finset.univ.filter fun σ => σ ≠ σ.symm
  let w : Equiv.Perm α → R := fun σ => ∏ i, M i (σ i)
  have hmem : ∀ σ (hσ : σ ∈ s), σ.symm ∈ s := by
    intro σ hσ
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact Ne.symm hσ
  have hinv : ∀ σ (hσ : σ ∈ s), (σ.symm).symm = σ := by
    intro σ hσ
    simp
  have hw : ∀ σ (hσ : σ ∈ s), w σ = w (σ.symm) := by
    intro σ hσ
    exact symmetric_perm_weight_inverse M hsym σ
  have hfixed : ∀ σ (hσ : σ ∈ s), σ.symm ≠ σ := by
    intro σ hσ
    exact Ne.symm (by simpa [s] using hσ)
  have hcancel := finite_involution_cancels hchar s
    (fun σ _ => σ.symm) w hw hfixed hmem hinv
  simpa [s, w] using hcancel

theorem perm_inverse_fixed_iff_involution {α : Type} [Fintype α]
    (σ : Equiv.Perm α) :
    σ = σ.symm ↔ ∀ i, σ (σ i) = i := by
  constructor
  · intro h i
    have h' := congrArg (fun τ : Equiv.Perm α => τ (σ i)) h
    simpa using h'
  · intro h
    ext i
    simpa using h (σ.symm i)

theorem involution_edges_form_matching {α : Type} (σ : Equiv.Perm α)
    (hsq : ∀ i, σ (σ i) = i) :
    (∀ i j, i ≠ j ∧ σ i = j → j ≠ i ∧ σ j = i) ∧
    (∀ i j k, i ≠ j ∧ σ i = j → i ≠ k ∧ σ i = k → j = k) := by
  constructor
  · intro i j hij
    refine ⟨Ne.symm hij.1, ?_⟩
    rw [← hij.2]
    exact hsq i
  · intro i j k hij hik
    exact hij.2.symm.trans hik.2

structure FiniteMatching (α : Type) where
  mate : α → Option α
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  mate_ne : ∀ a b, mate a = some b → a ≠ b
theorem FiniteMatching.ext {α : Type} {m n : FiniteMatching α}
    (h : m.mate = n.mate) : m = n := by
  cases m with
  | mk mate hsym hne =>
    cases n with
    | mk mate' hsym' hne' =>
      dsimp at h
      subst mate'
      congr

def InvolutivePerm (α : Type) := {σ : Equiv.Perm α // ∀ a, σ (σ a) = a}

def matchingMap {α : Type} [DecidableEq α] (m : FiniteMatching α) (a : α) : α :=
  (m.mate a).getD a

theorem matchingMap_involutive {α : Type} [DecidableEq α] (m : FiniteMatching α) :
    ∀ a, matchingMap m (matchingMap m a) = a := by
  intro a
  cases h : m.mate a with
  | none => simp [matchingMap, h]
  | some b =>
      have hb := m.mate_symm a b h
      simp [matchingMap, h, hb]

def matchingPerm {α : Type} [DecidableEq α] (m : FiniteMatching α) : Equiv.Perm α :=
  Equiv.mk (matchingMap m) (matchingMap m)
    (matchingMap_involutive m) (matchingMap_involutive m)
def matchingWeight {α R : Type} [Fintype α] [CommMonoid R]
    (diag : α → R) (M : α → α → R) (m : FiniteMatching α) : R :=
  ∏ a, match m.mate a with
    | none => diag a
    | some b => M a b

theorem matchingPerm_weight_eq {α R : Type} [Fintype α] [DecidableEq α] [CommMonoid R]
    (diag : α → R) (M : α → α → R)
    (hdiag : ∀ a, M a a = diag a) (m : FiniteMatching α) :
    (∏ a, M a (matchingPerm m a)) = matchingWeight diag M m := by
  unfold matchingWeight matchingPerm
  apply Finset.prod_congr rfl
  intro a ha
  cases h : m.mate a with
  | none => simp [matchingMap, h, hdiag]
  | some b => simp [matchingMap, h]
theorem matchingPerm_involutive {α : Type} [DecidableEq α] (m : FiniteMatching α) :
    ∀ a, matchingPerm m (matchingPerm m a) = a :=
  matchingMap_involutive m
def involutionMatching {α : Type} [DecidableEq α] (σ : InvolutivePerm α) :
    FiniteMatching α where
  mate a := if h : σ.1 a = a then none else some (σ.1 a)
  mate_symm := by
    intro a b hab
    by_cases hfix : σ.1 a = a
    · simp [hfix] at hab
    · have hb : σ.1 a = b := Option.some.inj (by simpa [hfix] using hab)
      subst b
      have hback := σ.2 a
      have hfixb : σ.1 (σ.1 a) ≠ σ.1 a := by
        intro heq
        exact (Ne.symm hfix) (hback.symm.trans heq)
      rw [hback]
      simp [Ne.symm hfix]
  mate_ne := by
    intro a b hab
    by_cases hfix : σ.1 a = a
    · simp [hfix] at hab
    · have hb : σ.1 a = b := Option.some.inj (by simpa [hfix] using hab)
      subst b
      exact Ne.symm hfix

theorem matchingPerm_involutionMatching {α : Type} [DecidableEq α]
    (σ : InvolutivePerm α) :
    matchingPerm (involutionMatching σ) = σ.1 := by
  ext a
  simp [matchingPerm, matchingMap, involutionMatching]
  by_cases h : σ.1 a = a <;> simp [h]

def matchingInvolPerm {α : Type} [DecidableEq α] (m : FiniteMatching α) :
    InvolutivePerm α :=
  ⟨matchingPerm m, matchingPerm_involutive m⟩

theorem involutionMatching_matchingInvolPerm {α : Type} [DecidableEq α]
    (m : FiniteMatching α) :
    involutionMatching (matchingInvolPerm m) = m := by
  cases m with
  | mk mate hsym hne =>
    apply FiniteMatching.ext
    funext a
    cases h : mate a with
    | none =>
        simp [involutionMatching, matchingInvolPerm, matchingPerm, matchingMap, h]
    | some b =>
        have hne' := hne a b h
        simp [involutionMatching, matchingInvolPerm, matchingPerm, matchingMap, h, Ne.symm hne']

def finiteMatchingEquiv {α : Type} [DecidableEq α] :
    InvolutivePerm α ≃ FiniteMatching α :=
  { toFun := involutionMatching
    invFun := matchingInvolPerm
    left_inv := by
      intro σ
      apply Subtype.ext
      exact matchingPerm_involutionMatching σ
    right_inv := involutionMatching_matchingInvolPerm }


theorem involution_sum_eq_matching_sum {α R : Type} [Fintype α] [DecidableEq α]
    [Fintype (InvolutivePerm α)] [Fintype (FiniteMatching α)] [CommSemiring R]
    (M : α → α → R) :
    (∑ σ : InvolutivePerm α, ∏ i, M i (σ.1 i)) =
      ∑ m : FiniteMatching α, ∏ i, M i (matchingPerm m i) := by
  calc
    (∑ σ : InvolutivePerm α, ∏ i, M i (σ.1 i)) =
        ∑ σ : InvolutivePerm α, ∏ i, M i (matchingPerm (involutionMatching σ) i) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [matchingPerm_involutionMatching]
    _ = ∑ m : FiniteMatching α, ∏ i, M i (matchingPerm m i) :=
      Equiv.sum_comp finiteMatchingEquiv
        (fun m : FiniteMatching α => ∏ i, M i (matchingPerm m i))

theorem symmetric_permutation_sum_eq_matching_sum {α R : Type} [Fintype α] [DecidableEq α]
    [Fintype (Equiv.Perm α)] [DecidableEq (Equiv.Perm α)]
    [Fintype (InvolutivePerm α)] [Fintype (FiniteMatching α)]
    [CommSemiring R] (hchar : ∀ x : R, x + x = 0)
    (M : α → α → R) (hsym : ∀ i j, M i j = M j i) :
    (∑ σ : Equiv.Perm α, ∏ i, M i (σ i)) =
      ∑ m : FiniteMatching α, ∏ i, M i (matchingPerm m i) := by
  classical
  let p : Equiv.Perm α → Prop := fun σ => σ = σ.symm
  let w : Equiv.Perm α → R := fun σ => ∏ i, M i (σ i)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm α))) p w
  have hnon := noninvolutive_symmetric_perm_sum_zero hchar M hsym
  have hsub :
      (∑ σ ∈ Finset.univ.filter p, w σ) =
        ∑ σ : InvolutivePerm α, w σ.1 := by
    rw [Finset.sum_subtype]
    · rfl
    · intro σ
      simp only [p, Finset.mem_filter, Finset.mem_univ, true_and]
      exact perm_inverse_fixed_iff_involution σ
  calc
    (∑ σ : Equiv.Perm α, w σ) =
        (∑ σ ∈ Finset.univ.filter p, w σ) +
          ∑ σ ∈ Finset.univ.filter (fun σ => ¬ p σ), w σ := hsplit.symm
    _ = ∑ m : FiniteMatching α, ∏ i, M i (matchingPerm m i) := by
      rw [hsub, hnon, involution_sum_eq_matching_sum M]
      simp
theorem char_two_perm_sign_smul {α R : Type} [DecidableEq α] [Fintype α]
    [Ring R] (hchar : ∀ x : R, x + x = 0) (σ : Equiv.Perm α) (x : R) :
    Equiv.Perm.sign σ • x = x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]
    simp
  · rw [h]
    have hx : x = -x := (eq_neg_iff_add_eq_zero).2 (hchar x)
    simpa using hx.symm


end P06CharTwoMatching


