-- Prove2me | Definitions.hex_f9.hex_a0.Def_CB_34
-- name    : CB_34
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:40:57.896272+00:00
-- url     : https://prove2.me/theorems/f9a0d9ec-964f-49cf-8cdf-19ff1756a28d
-- title:
--   Coordinating Boundaries library, part 34
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LM2.Prod` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib

section
open Finset
namespace CoordBoundaries.Throughput.LM2
variable {n K : ℕ}
noncomputable def Ep (P : ℕ → Fin K → ℝ) (u : (Fin n → Fin K) → ℝ) : ℝ :=
  ∑ f : Fin n → Fin K, (∏ t : Fin n, P t (f t)) * u f
noncomputable def Ec (P : ℕ → Fin K → ℝ) (t : ℕ) (g : Fin K → ℝ) : ℝ := ∑ i, P t i * g i
theorem Ep_prod (P : ℕ → Fin K → ℝ) (G : Fin n → Fin K → ℝ) :
    Ep P (fun f => ∏ t, G t (f t)) = ∏ t : Fin n, Ec P t (G t) := by
  unfold Ep Ec
  simp_rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem Ep_one (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) :
    Ep (n := n) P (fun _ => 1) = 1 := by
  have := Ep_prod (n := n) P (fun _ _ => 1)
  simp only [Finset.prod_const_one] at this
  rw [this]
  apply Finset.prod_eq_one
  intro t _
  simp [Ec, hP]
theorem Ep_add (P : ℕ → Fin K → ℝ) (u v : (Fin n → Fin K) → ℝ) :
    Ep P (fun f => u f + v f) = Ep P u + Ep P v := by
  unfold Ep; rw [← Finset.sum_add_distrib]; congr 1; ext f; ring
theorem Ep_smul (P : ℕ → Fin K → ℝ) (c : ℝ) (u : (Fin n → Fin K) → ℝ) :
    Ep P (fun f => c * u f) = c * Ep P u := by
  unfold Ep; rw [Finset.mul_sum]; congr 1; ext f; ring
theorem Ep_sub (P : ℕ → Fin K → ℝ) (u v : (Fin n → Fin K) → ℝ) :
    Ep P (fun f => u f - v f) = Ep P u - Ep P v := by
  unfold Ep; rw [← Finset.sum_sub_distrib]; congr 1; ext f; ring
theorem Ep_sum {ι : Type*} (s : Finset ι) (P : ℕ → Fin K → ℝ) (u : ι → (Fin n → Fin K) → ℝ) :
    Ep P (fun f => ∑ i ∈ s, u i f) = ∑ i ∈ s, Ep P (u i) := by
  unfold Ep; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
theorem Ep_mono (P : ℕ → Fin K → ℝ) (hP0 : ∀ t i, 0 ≤ P t i) (u v : (Fin n → Fin K) → ℝ)
    (h : ∀ f, u f ≤ v f) : Ep P u ≤ Ep P v := by
  unfold Ep
  apply Finset.sum_le_sum
  intro f _
  exact mul_le_mul_of_nonneg_left (h f) (Finset.prod_nonneg fun t _ => hP0 _ _)
theorem Ep_mul_coord (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) (a : Fin n)
    (u : (Fin n → Fin K) → ℝ) (hu : ∀ f c, u (Function.update f a c) = u f) (h : Fin K → ℝ) :
    Ep P (fun f => u f * h (f a)) = Ep P u * Ec P a h := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.2; omega⟩
  set e := Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin K) a
  set W : (Fin m → Fin K) → ℝ := fun g => ∏ t : Fin m, P (a.succAbove t) (g t)
  have hprod : ∀ x g, (∏ t : Fin (m + 1), P t (e (x, g) t)) = P a x * W g := by
    intro x g
    rw [Fin.prod_univ_succAbove _ a]
    simp [e, W, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hind : ∀ x x' g, u (e (x', g)) = u (e (x, g)) := by
    intro x x' g
    have : e (x', g) = Function.update (e (x, g)) a x' := by
      show Fin.insertNth (α := fun _ => Fin K) a x' g =
        Function.update (Fin.insertNth (α := fun _ => Fin K) a x g) a x'
      rw [Fin.update_insertNth]
    rw [this, hu]
  have hsplit : ∀ F : (Fin (m + 1) → Fin K) → ℝ, ∑ f, F f = ∑ x, ∑ g, F (e (x, g)) := by
    intro F
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
  have hEu : ∀ x, Ep P u = ∑ g, W g * u (e (x, g)) := by
    intro x
    unfold Ep
    rw [hsplit]
    simp_rw [hprod]
    calc ∑ x', ∑ g, P a x' * W g * u (e (x', g)) = ∑ x', P a x' * ∑ g, W g * u (e (x, g)) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [hind x x' g]; ring
      _ = ∑ g, W g * u (e (x, g)) := by rw [← Finset.sum_mul, hP, one_mul]
  have lhs : Ep P (fun f => u f * h (f a)) = ∑ x, P a x * h x * ∑ g, W g * u (e (x, g)) := by
    unfold Ep
    rw [hsplit]
    simp_rw [hprod]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : e (x, g) a = x := by simp [e, Fin.insertNth_apply_same]
    rw [this]; ring
  rw [lhs]
  unfold Ec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hEu x]; ring
theorem Ep_coord (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) (a : Fin n) (h : Fin K → ℝ) :
    Ep P (fun f => h (f a)) = Ec P a h := by
  have := Ep_mul_coord P hP a (fun _ => 1) (fun _ _ => rfl) h
  simp only [one_mul] at this
  rw [this, Ep_one P hP, one_mul]
theorem Ep_var (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) (hP0 : ∀ t i, 0 ≤ P t i)
    (j : Fin n) (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i) (X : Fin n → Fin K → ℝ)
    (hX0 : ∀ k i, 0 ≤ X k i) (hX1 : ∀ k i, X k i ≤ 1) (A : Finset (Fin n)) (hj : j ∉ A) :
    Ep P (fun f => g (f j) * (∑ k ∈ A, X k (f k) - ∑ k ∈ A, Ec P k (X k)) ^ 2) ≤
      Ec P j g * ∑ k ∈ A, Ec P k (X k) := by
  induction A using Finset.induction_on with
  | empty => simp [Ep]
  | insert a A ha ih =>
    have haj : a ≠ j := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    have hjA : j ∉ A := fun h => hj (Finset.mem_insert_of_mem h)
    set D : (Fin n → Fin K) → ℝ := fun f => ∑ k ∈ A, X k (f k) - ∑ k ∈ A, Ec P k (X k)
    have hDu : ∀ (f : Fin n → Fin K) (c : Fin K), D (Function.update f a c) = D f := by
      intro f c
      simp only [D]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (fun h : k = a => ha (h ▸ hk))]
    have hgu : ∀ (f : Fin n → Fin K) (c : Fin K), g (Function.update f a c j) = g (f j) := by
      intro f c; rw [Function.update_of_ne haj.symm]
    set ea := Ec P a (X a)
    have hexp : ∀ f, g (f j) * (∑ k ∈ insert a A, X k (f k) - ∑ k ∈ insert a A, Ec P k (X k)) ^ 2 =
        g (f j) * D f ^ 2 + (2 * g (f j) * D f) * (X a (f a) - ea) +
          g (f j) * (X a (f a) - ea) ^ 2 := by
      intro f
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [D, ea]; ring
    simp_rw [hexp]
    rw [Ep_add, Ep_add]
    have h2 : Ep P (fun f => (2 * g (f j) * D f) * (X a (f a) - ea)) = 0 := by
      rw [Ep_mul_coord P hP a (fun f => 2 * g (f j) * D f) (by intro f c; simp only [hgu, hDu])
        (fun i => X a i - ea)]
      have : Ec P a (fun i => X a i - ea) = 0 := by
        unfold Ec; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP]
        simp [ea, Ec]
      rw [this, mul_zero]
    have h3 : Ep P (fun f => g (f j) * (X a (f a) - ea) ^ 2) ≤ Ec P j g * ea := by
      rw [Ep_mul_coord P hP a (fun f => g (f j)) (by intro f c; simp only [hgu])
        (fun i => (X a i - ea) ^ 2), Ep_coord P hP j g]
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => mul_nonneg (hP0 _ _) (hg _))
      have hsq : Ec P a (fun i => (X a i - ea) ^ 2) = Ec P a (fun i => X a i ^ 2) - ea ^ 2 := by
        unfold Ec
        have : ∀ i, P a i * (X a i - ea) ^ 2 = P a i * X a i ^ 2 - 2 * ea * (P a i * X a i) + ea ^ 2 * P a i := by
          intro i; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP]
        simp only [ea, Ec]; ring
      rw [hsq]
      have : Ec P a (fun i => X a i ^ 2) ≤ ea := by
        unfold Ec
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hP0 _ _)
        nlinarith [hX0 a i, hX1 a i]
      nlinarith [sq_nonneg ea]
    have h1 := ih hjA
    rw [Finset.sum_insert ha, h2]
    simp only [D] at h1 ⊢
    nlinarith [h1, h3]
end CoordBoundaries.Throughput.LM2
end


