-- Prove2me | solution 1 for GeneralQPA.lemma_S4_30
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:05:11.178198+00:00
-- url     : https://prove2.me/submissions/1c103ec8-24ac-42ef-998b-8a671081661e

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
set_option autoImplicit false
namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

lemma q418_term_iff {d : ℕ} (x : Fin d → ℝ) (hx : Antitone x) (k : Fin d) (R : ℝ) (i : Fin d)
    (hi : k < i) : i ≤ realTerminal x k R ↔ x k - x i ≤ R := by
  have hne : (Finset.univ.filter fun i : Fin d =>
      ∀ h : i.val + 1 < d, R < x k - x (nextRow i h)).Nonempty := by
    refine ⟨⟨d - 1, by have := k.2; omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exfalso; have := k.2; have h' : d - 1 + 1 < d := h; omega
  unfold realTerminal
  rw [dif_pos hne]
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hmem
  constructor
  · intro hle
    have hi1 : 1 ≤ i.val := by have : k.val < i.val := hi; omega
    let j : Fin d := ⟨i.val - 1, by have := i.2; omega⟩
    have hjt : j < Finset.min' _ hne := by
      show i.val - 1 < (Finset.min' _ hne).val
      have : i.val ≤ (Finset.min' _ hne).val := hle
      omega
    have hjn : ¬ (j ∈ Finset.univ.filter fun i : Fin d =>
      ∀ h : i.val + 1 < d, R < x k - x (nextRow i h)) := by
      intro hj
      exact absurd (Finset.min'_le _ _ hj) (not_le.2 hjt)
    rw [Finset.mem_filter] at hjn
    push Not at hjn
    obtain ⟨h, hh⟩ := hjn (Finset.mem_univ _)
    have : nextRow j h = i := by
      apply Fin.ext; show i.val - 1 + 1 = i.val; omega
    rw [this] at hh
    linarith
  · intro hR
    by_contra hlt
    push Not at hlt
    have hk : (Finset.min' _ hne).val + 1 < d := by
      have : (Finset.min' _ hne).val < i.val := hlt
      have := i.2; omega
    have h1 := hmem.2 hk
    have hle : x i ≤ x (nextRow _ hk) := hx (by
      show (Finset.min' _ hne).val + 1 ≤ i.val
      have : (Finset.min' _ hne).val < i.val := hlt
      omega)
    linarith

lemma q430_inv {n n' e : ℝ} (he : 0 < e) (hn : e ≤ |n|) (hn' : e ≤ |n'|) :
    |1 / n - 1 / n'| ≤ |n - n'| / e ^ 2 := by
  have h0 : n ≠ 0 := by rintro rfl; simp at hn; linarith
  have h0' : n' ≠ 0 := by rintro rfl; simp at hn'; linarith
  have : 1 / n - 1 / n' = (n' - n) / (n * n') := by field_simp
  rw [this, abs_div, abs_mul, abs_sub_comm]
  apply div_le_div₀ (abs_nonneg _) le_rfl (by positivity)
  nlinarith [mul_le_mul hn hn' he.le (le_trans he.le hn)]

lemma q430_t1 {p D n n' e : ℝ} (he : 0 < e) (hD : e ≤ |D|) (hn : e ≤ |n|) (hn' : e ≤ |n'|) :
    |p / (n * D) - p / (n' * D)| ≤ |p| / e ^ 3 * |n - n'| := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD; linarith
  have h0 : n ≠ 0 := by rintro rfl; simp at hn; linarith
  have h0' : n' ≠ 0 := by rintro rfl; simp at hn'; linarith
  have : p / (n * D) - p / (n' * D) = (p / D) * (1 / n - 1 / n') := by field_simp
  rw [this, abs_mul]
  have h1 : |p / D| ≤ |p| / e := by
    rw [abs_div]; exact div_le_div_of_nonneg_left (abs_nonneg _) he hD
  have h2 := q430_inv he hn hn'
  calc |p / D| * |1 / n - 1 / n'| ≤ |p| / e * (|n - n'| / e ^ 2) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = |p| / e ^ 3 * |n - n'| := by field_simp

lemma q430_t2 {n n' R e : ℝ} (he : 0 < e) (hn : e ≤ n) (hn' : e ≤ n') :
    |(if n ≤ R then 1 / n - 1 / R else 0) - (if n' ≤ R then 1 / n' - 1 / R else 0)| ≤
      |n - n'| / e ^ 2 := by
  have key : ∀ a b : ℝ, e ≤ a → e ≤ b → a ≤ R → R < b →
      |(1 / a - 1 / R) - 0| ≤ |a - b| / e ^ 2 := by
    intro a b ha hb h1 h2
    have := q430_inv (n := a) (n' := R) he (by rw [abs_of_pos (by linarith)]; exact ha)
      (by rw [abs_of_pos (by linarith)]; linarith)
    rw [sub_zero]
    refine this.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  by_cases h1 : n ≤ R <;> by_cases h2 : n' ≤ R
  · simp only [if_pos h1, if_pos h2]
    have := q430_inv (n := n) (n' := n') he (by rw [abs_of_pos (by linarith)]; exact hn)
      (by rw [abs_of_pos (by linarith)]; exact hn')
    have e2 : 1 / n - 1 / R - (1 / n' - 1 / R) = 1 / n - 1 / n' := by ring
    rw [e2]; exact this
  · simp only [if_pos h1, if_neg h2]
    exact key n n' hn hn' h1 (not_le.1 h2)
  · simp only [if_neg h1, if_pos h2]
    have := key n' n hn' hn h2 (not_le.1 h1)
    rw [sub_zero] at this
    rw [zero_sub, abs_neg, abs_sub_comm n n']
    exact this
  · simp only [if_neg h1, if_neg h2]
    simp; positivity

/-- the per-row summand -/
noncomputable def q430H {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  (if i = k then 0 else p i / (nGap x k i * specGap p k i)) +
    (if k < i ∧ x k - x i ≤ R then 1 / nGap x k i - 1 / R else 0)

lemma q430_eq {d : ℕ} (p : Fin d → ℝ) (k : Fin d) {R : ℝ} (hR : 0 ≤ R) (x : Fin d → ℝ)
    (hx : Antitone x) : oneSiteCoeff p k R x = ∑ i, q430H p k R x i := by
  unfold oneSiteCoeff q430H
  rw [Finset.sum_add_distrib, ← Finset.filter_ne' Finset.univ k, Finset.sum_filter,
    Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = k <;> simp [h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : k < i
    · have := q418_term_iff x hx k R i h
      by_cases hc : x k - x i ≤ R
      · have h3 : i ≤ realTerminal x k R := this.2 hc
        simp [h, hc, h3]
      · have h3 : ¬ i ≤ realTerminal x k R := fun h' => hc (this.1 h')
        simp [h, hc, h3]
    · simp [h]

lemma q430_coord {d : ℕ} (x y : Fin d → ℝ) (j : Fin d) : |x j - y j| ≤ l2dist x y := by
  unfold l2dist
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => (x i - y i) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

lemma q430_row {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (e : ℝ) (he : 0 < e)
    (hg : ∀ i j : Fin d, i < j → e < p i - p j) (R : ℝ) (x y : Fin d → ℝ)
    (hx : x ∈ typicalRegion p e) (hy : y ∈ typicalRegion p e) (i : Fin d) :
    |q430H p k R x i - q430H p k R y i| ≤
      (|p i| / e ^ 3 + 1 / e ^ 2) * |(x k - x i) - (y k - y i)| := by
  obtain ⟨_, _, _, hxg, _⟩ := hx
  obtain ⟨_, _, _, hyg, _⟩ := hy
  have hA : 0 ≤ |p i| / e ^ 3 := by positivity
  have hB : 0 ≤ 1 / e ^ 2 := by positivity
  unfold q430H
  rcases lt_trichotomy i k with h | h | h
  · have h1 : ¬ k < i := not_lt.2 h.le
    simp only [if_neg h.ne, if_neg (fun hh : k < i ∧ _ => h1 hh.1), add_zero]
    have hD : e ≤ |specGap p k i| := by
      unfold specGap; rw [abs_of_neg (by linarith [hg i k h])]; linarith [hg i k h]
    have := q430_t1 (p := p i) (n := nGap x k i) (n' := nGap y k i) he hD
      (by unfold nGap; rw [abs_of_nonpos (by linarith [hxg i k h])]; linarith [hxg i k h])
      (by unfold nGap; rw [abs_of_nonpos (by linarith [hyg i k h])]; linarith [hyg i k h])
    refine this.trans ?_
    unfold nGap
    nlinarith [abs_nonneg ((x k - x i) - (y k - y i))]
  · subst h
    simp only [lt_irrefl, false_and, if_true, if_false, add_zero, sub_self, abs_zero]
    positivity
  · have hD : e ≤ |specGap p k i| := by
      unfold specGap; rw [abs_of_pos (by linarith [hg k i h])]; linarith [hg k i h]
    have hn := hxg k i h
    have hn' := hyg k i h
    have hik : i ≠ k := h.ne'
    simp only [if_neg hik, h, true_and]
    have t1 := q430_t1 (p := p i) (n := nGap x k i) (n' := nGap y k i) he hD
      (by unfold nGap; rw [abs_of_pos (by linarith)]; exact hn)
      (by unfold nGap; rw [abs_of_pos (by linarith)]; exact hn')
    have t2 := q430_t2 (R := R) (n := nGap x k i) (n' := nGap y k i) he hn hn'
    have e1 : ∀ a b c d' : ℝ, (a + b) - (c + d') = (a - c) + (b - d') := fun a b c d' => by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    unfold nGap at t1 t2 ⊢
    have : 1 / e ^ 2 * |(x k - x i) - (y k - y i)| = |(x k - x i) - (y k - y i)| / e ^ 2 := by ring
    nlinarith

theorem main {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    ∃ L : ℝ, ∀ R : ℝ, 0 < R → ∀ x ∈ typicalRegion p ϵ, ∀ y ∈ typicalRegion p ϵ,
      |oneSiteCoeff p k R x - oneSiteCoeff p k R y| ≤ L * l2dist x y := by
  obtain ⟨he, hg⟩ := hϵ
  set S : ℝ := ∑ j, |p j| with hS
  set A : ℝ := S / ϵ ^ 3 + 1 / ϵ ^ 2 with hA
  refine ⟨2 * d * A, fun R hR x hx y hy => ?_⟩
  rw [q430_eq p k hR.le x hx.1, q430_eq p k hR.le y hy.1, ← Finset.sum_sub_distrib]
  have hA0 : 0 ≤ A := by positivity
  have hc : ∀ i : Fin d, (|p i| / ϵ ^ 3 + 1 / ϵ ^ 2) * |(x k - x i) - (y k - y i)| ≤
      A * (2 * l2dist x y) := by
    intro i
    have h1 : |p i| ≤ S := Finset.single_le_sum (f := fun j => |p j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 : |p i| / ϵ ^ 3 ≤ S / ϵ ^ 3 := div_le_div_of_nonneg_right h1 (by positivity)
    have hnn : |(x k - x i) - (y k - y i)| ≤ 2 * l2dist x y := by
      have : (x k - x i) - (y k - y i) = (x k - y k) - (x i - y i) := by ring
      rw [this]
      linarith [abs_sub (x k - y k) (x i - y i), q430_coord x y k, q430_coord x y i]
    exact mul_le_mul (by linarith) hnn (abs_nonneg _) hA0
  calc |∑ i, (q430H p k R x i - q430H p k R y i)|
      ≤ ∑ i, |q430H p k R x i - q430H p k R y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, A * (2 * l2dist x y) :=
        Finset.sum_le_sum fun i _ => (q430_row p k ϵ he hg R x y hx hy i).trans (hc i)
    _ = 2 * d * A * l2dist x y := by simp; ring

end GeneralQPA

theorem solution {d : ℕ} (p : Fin d → ℝ) (hp : GeneralQPA.IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : GeneralQPA.IsAdmissibleEps p ϵ) :
    ∃ L : ℝ, ∀ R : ℝ, 0 < R → ∀ x ∈ GeneralQPA.typicalRegion p ϵ, ∀ y ∈ GeneralQPA.typicalRegion p ϵ,
      |GeneralQPA.oneSiteCoeff p k R x - GeneralQPA.oneSiteCoeff p k R y| ≤ L * GeneralQPA.l2dist x y :=
  GeneralQPA.main p hp k ϵ hϵ
