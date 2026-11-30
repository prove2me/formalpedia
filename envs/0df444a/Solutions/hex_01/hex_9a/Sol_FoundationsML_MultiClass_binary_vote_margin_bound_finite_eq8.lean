-- Prove2me | solution 1 for FoundationsML.MultiClass.binary_vote_margin_bound_finite_eq8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:11:13.338335+00:00
-- url     : https://prove2.me/submissions/035983f7-0b7b-48eb-85ea-e0ddf91645bd

import Mathlib
import Theorems.hex_3a.hex_ce.Thm_FoundationsML_MultiClass_multiclass_vote_margin_bound_finite_uniform_N

open FoundationsML.MultiClass

open MeasureTheory Finset in
theorem solution {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hh : ∀ j x, h j x = 1 ∨ h j x = -1) (hmeas : ∀ j, Measurable (h j))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × Bool), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ → ∀ N : ℕ, 0 < N →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          2 * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log (N * (N + 1) ^ 2 * Fintype.card J ^ N / δ) / (2 * m)) := by
  classical
  set h' : J → X → Bool → ℝ := fun j x l => if h j x = (if l then 1 else -1) then 1 else 0 with hh'
  have h01 : ∀ j x l, h' j x l = 0 ∨ h' j x l = 1 := by
    intro j x l; simp only [hh']; split_ifs <;> simp
  have hm' : ∀ j l, Measurable fun x => h' j x l := by
    intro j l
    exact Measurable.ite (measurableSet_eq_fun (hmeas j) measurable_const) measurable_const
      measurable_const
  have herase : ∀ l : Bool, (univ.erase l : Finset Bool) = {!l} := by
    intro l; cases l <;> decide
  have key : ∀ (a : J → ℝ) (x : X) (l : Bool),
      ∑ j, a j * h' j x l - (univ.erase l).sup' univ_nontrivial.erase_nonempty
        (fun l' => ∑ j, a j * h' j x l') = (if l then (1 : ℝ) else -1) * ∑ j, a j * h j x := by
    intro a x l
    have hs : (univ.erase l).sup' univ_nontrivial.erase_nonempty
        (fun l' => ∑ j, a j * h' j x l') = ∑ j, a j * h' j x (!l) := by
      simp only [herase l, sup'_singleton]
    rw [hs, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hh']
    rcases hh j x with e | e <;> cases l <;> simp [e] <;> norm_num
  obtain ⟨E, hE, hEμ, hEb⟩ := multiclass_vote_margin_bound_finite_uniform_N D h' h01 hm' m hm δ hδ
  refine ⟨E, hE, hEμ, fun S hS a ha0 ha1 θ hθ N hN => ?_⟩
  have := hEb S hS a ha0 ha1 θ hθ N hN
  simp only [key, Fintype.card_bool, Nat.cast_ofNat] at this
  exact this
