-- Prove2me | solution 1 for DynSort.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:52:58.282061+00:00
-- url     : https://prove2.me/submissions/f4aed110-57e7-4ae3-b516-37eeec95e7bf

import Mathlib
import Definitions.hex_ce.hex_1e.Def_DynSort_cost
import Definitions.hex_98.hex_60.Def_DynSort_cross

set_option autoImplicit false

namespace DS5
open DynSort MeasureTheory

/-- The crossing indicator of one adjacent pair. -/
noncomputable def g (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  Set.indicator (Set.Ico (min p.1 p.2) (max p.1 p.2)) (fun _ => (1 : ℝ)) z

lemma g_eq (p : ℝ × ℝ) (z : ℝ) :
    g p z = if (z < p.1) ≠ (z < p.2) then 1 else 0 := by
  unfold g
  rw [Set.indicator_apply]
  simp only [Set.mem_Ico, min_le_iff, lt_max_iff]
  by_cases h1 : z < p.1 <;> by_cases h2 : z < p.2
  · rw [if_neg (by intro h; rcases h with ⟨h3 | h3, _⟩ <;> linarith)]
    simp [h1, h2]
  · rw [if_pos ⟨Or.inr (by linarith), Or.inl h1⟩]
    simp [h1, h2]
  · rw [if_pos ⟨Or.inl (by linarith), Or.inr h2⟩]
    simp [h1, h2]
  · rw [if_neg (by intro h; rcases h with ⟨_, h3 | h3⟩ <;> linarith)]
    simp [h1, h2]

lemma len_filter (L : List (ℝ × ℝ)) (z : ℝ) :
    ((L.filter (fun p => decide ((z < p.1) ≠ (z < p.2)))).length : ℝ) =
      (L.map (fun p => g p z)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, g_eq]
    by_cases h : (z < p.1) ≠ (z < p.2)
    · rw [if_pos (by simpa using h), if_pos h, List.length_cons]
      push_cast; rw [ih]; ring
    · rw [if_neg (by simpa using h), if_neg h, ih]; ring

lemma g_int (p : ℝ × ℝ) : Integrable (g p) ∧ ∫ z, g p z = |p.2 - p.1| := by
  refine ⟨?_, ?_⟩
  · unfold g
    exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  · unfold g
    rw [integral_indicator_const _ measurableSet_Ico]
    simp only [smul_eq_mul, mul_one]
    rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by
      have := min_le_max (a := p.1) (b := p.2); linarith), max_sub_min_eq_abs', abs_sub_comm]

lemma sum_int (L : List (ℝ × ℝ)) :
    Integrable (fun z => (L.map (fun p => g p z)).sum) ∧
      ∫ z, (L.map (fun p => g p z)).sum = (L.map (fun p => |p.2 - p.1|)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨hi, he⟩ := g_int p
    refine ⟨hi.add ih.1, ?_⟩
    rw [integral_add hi ih.1, he, ih.2]




theorem cost_eq (S : List ℝ) :
    MeasureTheory.Integrable (fun z : ℝ => (cross z S : ℝ)) ∧
      cost S = ∫ z : ℝ, (cross z S : ℝ) := by
  have hfun : (fun z : ℝ => (cross z S : ℝ)) =
      fun z => ((S.zip S.tail).map (fun p => g p z)).sum := by
    funext z
    exact len_filter _ z
  obtain ⟨hi, he⟩ := sum_int (S.zip S.tail)
  rw [hfun]
  exact ⟨hi, by rw [he]; rfl⟩

lemma cross_nil (z : ℝ) : cross z [] = 0 := by simp [cross]

lemma cross_one (z x : ℝ) : cross z [x] = 0 := by simp [cross]

lemma cross_cc (z x y : ℝ) (r : List ℝ) :
    cross z (x :: y :: r) = (if (z < x) ≠ (z < y) then 1 else 0) + cross z (y :: r) := by
  unfold cross
  simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons]
  by_cases h : (z < x) ≠ (z < y)
  · rw [if_pos (by simpa using h), if_pos h, List.length_cons]; omega
  · rw [if_neg (by simpa using h), if_neg h]; omega

lemma cross_le_cons (z x : ℝ) (l : List ℝ) : cross z l ≤ cross z (x :: l) := by
  cases l with
  | nil => simp [cross_nil]
  | cons y r => rw [cross_cc]; omega

lemma tri (z a x : ℝ) (l : List ℝ) :
    cross z (a :: l) ≤ (if (z < a) ≠ (z < x) then 1 else 0) + cross z (x :: l) := by
  cases l with
  | nil => rw [cross_one]; omega
  | cons y r =>
    rw [cross_cc, cross_cc]
    by_cases h1 : z < a <;> by_cases h2 : z < x <;> by_cases h3 : z < y <;> simp [h1, h2, h3] <;> omega

lemma sub_le (z : ℝ) {l₁ l₂ : List ℝ} (h : l₁.Sublist l₂) :
    (∀ a, cross z (a :: l₁) ≤ cross z (a :: l₂)) ∧ cross z l₁ ≤ cross z l₂ := by
  induction h with
  | slnil => exact ⟨fun _ => le_rfl, le_rfl⟩
  | cons x _ ih =>
    refine ⟨fun a => ?_, (ih.2).trans (cross_le_cons z x _)⟩
    calc cross z (a :: _) ≤ cross z (a :: _) := ih.1 a
      _ ≤ (if (z < a) ≠ (z < x) then 1 else 0) + cross z (x :: _) := tri z a x _
      _ = cross z (a :: x :: _) := (cross_cc z a x _).symm
  | cons_cons x _ ih =>
    refine ⟨fun a => ?_, ih.1 x⟩
    rw [cross_cc, cross_cc]
    have := ih.1 x
    omega

lemma cross_const (z : ℝ) (P : Prop) (l : List ℝ) (h : ∀ x ∈ l, (z < x ↔ P)) :
    cross z l = 0 := by
  induction l with
  | nil => exact cross_nil z
  | cons x r ih =>
    cases r with
    | nil => exact cross_one z x
    | cons y r' =>
      rw [cross_cc, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      have hx := h x (by simp)
      have hy := h y (by simp)
      rw [if_neg (by rw [ne_eq, not_not]; exact propext (hx.trans hy.symm))]

end DS5

open DynSort in
theorem solution (S S' : List ℝ) (h : S'.Sublist S) :
    (∀ z : ℝ, cross z S' ≤ cross z S) ∧
      ∀ C : ℝ, (∀ z : ℝ, (cross z S : ℝ) ≤ C) → cost S' ≤ C * opt S' := by
  refine ⟨fun z => (DS5.sub_le z h).2, ?_⟩
  intro C hC
  rcases hM : S'.max? with _ | M
  · rw [List.max?_eq_none_iff] at hM
    subst hM
    simp [cost, opt]
  rcases hm : S'.min? with _ | m
  · rw [List.min?_eq_none_iff] at hm
    subst hm
    simp at hM
  have hM' := List.max?_eq_some_iff.1 hM
  have hm' := List.min?_eq_some_iff.1 hm
  have hmM : m ≤ M := (hm'.2 M hM'.1)
  have hopt : opt S' = M - m := by simp [opt, hM, hm]
  rw [hopt]
  obtain ⟨hi, he⟩ := DS5.cost_eq S'
  rw [he]
  have hle : ∀ z, (cross z S' : ℝ) ≤ Set.indicator (Set.Icc m M) (fun _ => C) z := by
    intro z
    by_cases hz : z ∈ Set.Icc m M
    · rw [Set.indicator_of_mem hz]
      exact (Nat.cast_le.2 ((DS5.sub_le z h).2)).trans (hC z)
    · rw [Set.indicator_of_notMem hz]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · rw [DS5.cross_const z True S' (fun x hx => by
          simp only [iff_true]; exact lt_of_lt_of_le hz (hm'.2 x hx))]
        simp
      · rw [DS5.cross_const z False S' (fun x hx => by
          simp only [iff_false, not_lt]; exact (hM'.2 x hx).trans hz.le)]
        simp
  have hint : MeasureTheory.Integrable (Set.indicator (Set.Icc m M) (fun _ => C)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  calc ∫ z, (cross z S' : ℝ) ≤ ∫ z, Set.indicator (Set.Icc m M) (fun _ => C) z :=
        MeasureTheory.integral_mono hi hint hle
    _ = C * (M - m) := by
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
        MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring

#print axioms solution
