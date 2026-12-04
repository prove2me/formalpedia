-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P30.arbitrary_preimage_sizes
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:03:42.390953+00:00
-- url     : https://prove2.me/submissions/cea311dd-c422-4a2f-8236-b41a67d67499

import Definitions.hex_df.hex_3e.Def_QAlgorithms_Papers_Independent_Intakenext100_P30

open scoped BigOperators

theorem solution {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y) (epsilon : ℝ) (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1) :
    1 - epsilon ≤ (Fintype.card X : ℝ)⁻¹ *
      ∑ x : X, if epsilon * (Fintype.card X : ℝ) / (Fintype.card Y : ℝ) ≤
        (Fintype.card {a : X // f a = f x} : ℝ) then 1 else 0 := by
  classical
  set T : ℝ := epsilon * (Fintype.card X : ℝ) / (Fintype.card Y : ℝ) with hT
  set n : Y → ℝ := fun y => (Fintype.card {a : X // f a = y} : ℝ) with hn
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hsplit : ∀ x : X, (if T ≤ n (f x) then (1 : ℝ) else 0) =
      1 - (if n (f x) < T then (1 : ℝ) else 0) := by
    intro x
    by_cases h : T ≤ n (f x)
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hfib : ∑ x : X, (if n (f x) < T then (1 : ℝ) else 0) =
      ∑ y : Y, n y * (if n y < T then (1 : ℝ) else 0) := by
    rw [← Fintype.sum_fiberwise f (fun x => if n (f x) < T then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∀ i : {x // f x = y}, (if n (f i.1) < T then (1 : ℝ) else 0) =
        (if n y < T then (1 : ℝ) else 0) := fun i => by rw [i.2]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hbound : ∑ y : Y, n y * (if n y < T then (1 : ℝ) else 0) ≤
      ∑ _y : Y, T := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h : n y < T
    · simp [h, h.le]
    · have hT0 : 0 ≤ T := by positivity
      simp [h, hT0]
  have hsumT : ∑ _y : Y, T = epsilon * Fintype.card X := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hT]
    field_simp
  have key : ∑ x : X, (if T ≤ n (f x) then (1 : ℝ) else 0) ≥
      (Fintype.card X : ℝ) - epsilon * Fintype.card X := by
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    linarith [hfib, hbound, hsumT]
  show 1 - epsilon ≤ (Fintype.card X : ℝ)⁻¹ *
      ∑ x : X, (if T ≤ n (f x) then (1 : ℝ) else 0)
  rw [ge_iff_le] at key
  rw [le_inv_mul_iff₀ hX]
  linarith
