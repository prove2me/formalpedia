-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.value_span_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:09.256567+00:00
-- url     : https://prove2.me/submissions/da893e24-e9ae-4f5c-a493-8b1d14834833

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPVSB
open RobustOpt2009.RobustMDP

lemma bdd_simplex {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∀ x ∈ S, ∑ j, x j * v j ≤ ∑ j, |v j| := by
  intro x hx
  have hx' : x ∈ stdSimplex ℝ (Fin n) := hS hx
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hx'.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx'.2]; exact Finset.single_le_sum (fun i _ => hx'.1 i) (Finset.mem_univ j)
  calc x j * v j ≤ x j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

lemma row_step {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w w' : Fin n → ℝ) (K : ℝ) (hw : ∀ j, w j ≤ w' j + K) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) ≤
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * w' j) '' S) + K := by
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * w' j) '' S) := by
    refine ⟨∑ j, |w' j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_simplex S hS w' p hp
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  have hpS := hS hp
  have h1 : ∑ j, p j * w j ≤ ∑ j, p j * w' j + K := by
    calc ∑ j, p j * w j ≤ ∑ j, p j * (w' j + K) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hpS.1 j)
      _ = ∑ j, p j * w' j + K * ∑ j, p j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, p j * w' j + K := by rw [hpS.2, mul_one]
  exact le_trans h1 (add_le_add (le_csSup hb ⟨p, hp, rfl⟩) (le_refl K))

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]


lemma sigma_le {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w : Fin n → ℝ) (c : ℝ) (hc : ∀ j, w j ≤ c) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) ≤ c := by
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  have hp' := hS hp
  calc ∑ j, p j * w j ≤ ∑ j, p j * c := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hp'.1 j)
    _ = c := by rw [← Finset.sum_mul, hp'.2, one_mul]

lemma le_sigma {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w : Fin n → ℝ) (c : ℝ) (hc : ∀ j, c ≤ w j) :
    c ≤ sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) := by
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) := by
    refine ⟨∑ j, |w j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_simplex S hS w p hp
  obtain ⟨p, hp⟩ := hne
  have hp' := hS hp
  calc c = ∑ j, p j * c := by rw [← Finset.sum_mul, hp'.2, one_mul]
    _ ≤ ∑ j, p j * w j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hp'.1 j)
    _ ≤ _ := le_csSup hb ⟨p, hp, rfl⟩

/-- One-sided stage bound. -/
lemma stage {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) (Cs : ℝ)
    (hc : ∀ t i k a, |M.cost t i a - M.cost t k a| ≤ Cs) (t : Fin N) (w : Fin n → ℝ) (Sp : ℝ)
    (hw : ∀ j k, |w j - w k| ≤ Sp) (i k : Fin n) :
    (⨅ a : Fin m, Robust.actionValue M t i a w) - (⨅ a : Fin m, Robust.actionValue M t k a w) ≤ Sp + Cs := by
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := fun a : Fin m => Robust.actionValue M t k a w)
  rw [← ha]
  have h1 : (⨅ a : Fin m, Robust.actionValue M t i a w) ≤ Robust.actionValue M t i a w :=
    ciInf_le (Set.finite_range _).bddBelow a
  obtain ⟨jM, -, hjM⟩ := Finset.exists_max_image Finset.univ w ⟨i, Finset.mem_univ _⟩
  obtain ⟨jm, -, hjm⟩ := Finset.exists_min_image Finset.univ w ⟨i, Finset.mem_univ _⟩
  have s1 := sigma_le (M.rows t i a) (M.rows_nonempty t i a) (M.rows_simplex t i a) w (w jM)
    (fun j => hjM j (Finset.mem_univ _))
  have s2 := le_sigma (M.rows t k a) (M.rows_nonempty t k a) (M.rows_simplex t k a) w (w jm)
    (fun j => hjm j (Finset.mem_univ _))
  have h3 := (le_abs_self _).trans (hw jM jm)
  have h4 := (le_abs_self _).trans (hc t i k a)
  unfold Robust.actionValue at h1 ⊢
  linarith

end RDPVSB

open RobustOpt2009.RobustMDP RDPVSB in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) (Cs Ts : ℝ)
    (hc : ∀ t i k a, |M.cost t i a - M.cost t k a| ≤ Cs)
    (hT : ∀ i k, |M.terminal i - M.terminal k| ≤ Ts) :
    ∀ (t : ℕ) (i k : Fin n),
      |Robust.robustValue M t i - Robust.robustValue M t k| ≤ Ts + ((N - t : ℕ) : ℝ) * Cs := by
  have key : ∀ r t, N ≤ t + r → ∀ i k : Fin n,
      |Robust.robustValue M t i - Robust.robustValue M t k| ≤ Ts + ((N - t : ℕ) : ℝ) * Cs := by
    intro r
    induction r with
    | zero =>
      intro t ht i k
      rw [rv_ge M t (by omega), show N - t = 0 by omega]; simpa using hT i k
    | succ r ih =>
      intro t ht i k
      by_cases h : t < N
      · have hN : Ts + ((N - t : ℕ) : ℝ) * Cs = (Ts + ((N - (t + 1) : ℕ) : ℝ) * Cs) + Cs := by
          rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
        have e : ∀ j, Robust.robustValue M t j =
            ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ j a (Robust.robustValue M (t + 1)) :=
          fun j => congrFun (rv_lt M t h) j
        rw [e i, e k, hN, abs_sub_le_iff]
        constructor
        · exact stage M Cs hc ⟨t, h⟩ _ _ (ih (t + 1) (by omega)) i k
        · exact stage M Cs hc ⟨t, h⟩ _ _ (ih (t + 1) (by omega)) k i
      · rw [rv_ge M t h, show N - t = 0 by omega]; simpa using hT i k
  exact fun t i k => key N t (by omega) i k
