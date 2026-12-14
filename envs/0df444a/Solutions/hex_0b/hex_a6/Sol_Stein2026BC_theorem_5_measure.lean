-- Prove2me | solution 1 for Stein2026BC.theorem_5_measure
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:31:16.943578+00:00
-- url     : https://prove2.me/submissions/2fc7cfd1-db24-461a-97d3-59f4b44832b7

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Stein2026BC

open Finset MeasureTheory

/-! ## One observation: Theorem 1 and Corollary 1.1 -/

/-- Integral of a function equal to `c₁` on `s` and `c₂` off `s`, for a probability measure. -/
theorem integral_two_values {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (c₁ c₂ : ℝ) :
    ∫ x, (s.indicator (fun _ => c₁) x + sᶜ.indicator (fun _ => c₂) x) ∂μ =
      μ.real s * c₁ + (1 - μ.real s) * c₂ := by
  rw [integral_add ((integrable_const c₁).indicator hs)
      ((integrable_const c₂).indicator hs.compl),
    integral_indicator_const c₁ hs, integral_indicator_const c₂ hs.compl,
    probReal_compl_eq_one_sub hs, smul_eq_mul, smul_eq_mul]

/-- Sum over the indices other than `k` of a function that is constant off `k`. -/
theorem sum_split {N : ℕ} (k : Fin N) (f : Fin N → ℝ) :
    ∑ j, f j = f k + ∑ j ∈ univ.erase k, f j := by
  rw [Finset.add_sum_erase _ _ (mem_univ k)]

theorem card_erase_real {N : ℕ} (k : Fin N) : ((univ.erase k).card : ℝ) = (N : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Fin.pos k).ne'), Nat.cast_one]

/-- Theorem 1: the success probability of the single-observation strategy, when `A k` is
the target, is `(1/N)(1 + P_k(A_k) - average{P_j(A_j) | j ≠ k})`. -/
theorem theorem_1 {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)] (A : ∀ j, Set (Ω j))
    (hA : ∀ j, MeasurableSet (A j)) (k : Fin N) :
    oneObsSuccess P A k =
      (1 / (N : ℝ)) * (1 + (P k).real (A k) -
        (∑ j ∈ univ.erase k, (P j).real (A j)) / ((N : ℝ) - 1)) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold oneObsSuccess
  simp_rw [integral_two_values (P _) (hA _)]
  rw [sum_split k]
  have hrest : ∑ j ∈ univ.erase k, (1 / (N : ℝ)) *
      ((P j).real (A j) * (if j = k then 1 else 0) +
        (1 - (P j).real (A j)) * (if j = k then 0 else 1 / ((N : ℝ) - 1))) =
      (1 / (N : ℝ)) * (∑ j ∈ univ.erase k, (1 - (P j).real (A j))) / ((N : ℝ) - 1) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [if_neg (ne_of_mem_erase hj), if_neg (ne_of_mem_erase hj)]
    ring
  rw [hrest, sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_real]
  rw [if_pos rfl, if_pos rfl]
  field_simp
  ring

/-- Theorem 1, strict form: if `A k` has the largest probability (and `N ≥ 2`) the
strategy succeeds with probability greater than `1/N`. -/
theorem theorem_1_gt {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)] (A : ∀ j, Set (Ω j))
    (hA : ∀ j, MeasurableSet (A j)) (k : Fin N)
    (hmax : ∀ j, j ≠ k → (P j).real (A j) < (P k).real (A k)) :
    1 / (N : ℝ) < oneObsSuccess P A k := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [theorem_1 hN P A hA k]
  have hne : (univ.erase k).Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ k := by
      by_contra h
      push Not at h
      have : Fintype.card (Fin N) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
      simp at this
      omega
    exact ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩
  have hlt : ∑ j ∈ univ.erase k, (P j).real (A j) <
      ∑ j ∈ univ.erase k, (P k).real (A k) :=
    sum_lt_sum_of_nonempty hne fun j hj => hmax j (ne_of_mem_erase hj)
  rw [sum_const, nsmul_eq_mul, card_erase_real] at hlt
  have havg : (∑ j ∈ univ.erase k, (P j).real (A j)) / ((N : ℝ) - 1) < (P k).real (A k) := by
    rw [div_lt_iff₀ hN1]
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  rw [mul_comm]
  calc 1 / (N : ℝ) = 1 * (1 / (N : ℝ)) := (one_mul _).symm
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      linarith

/-- Corollary 1.1: the strategy that declares the chosen set smallest when the point falls
outside it succeeds with probability `(1/N)(1 - P_k(A_k) + average{P_j(A_j) | j ≠ k})`. -/
theorem corollary_1_1 {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)] (A : ∀ j, Set (Ω j))
    (hA : ∀ j, MeasurableSet (A j)) (k : Fin N) :
    oneObsMinSuccess P A k =
      (1 / (N : ℝ)) * (1 - (P k).real (A k) +
        (∑ j ∈ univ.erase k, (P j).real (A j)) / ((N : ℝ) - 1)) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have key : ∀ j, ∫ x, ((A j)ᶜ.indicator (fun _ => if j = k then (1 : ℝ) else 0) x +
      (A j).indicator (fun _ => if j = k then (0 : ℝ) else 1 / ((N : ℝ) - 1)) x) ∂(P j) =
      (1 - (P j).real (A j)) * (if j = k then 1 else 0) +
        (P j).real (A j) * (if j = k then 0 else 1 / ((N : ℝ) - 1)) := by
    intro j
    rw [integral_add ((integrable_const _).indicator (hA j).compl)
        ((integrable_const _).indicator (hA j)),
      integral_indicator_const _ (hA j).compl, integral_indicator_const _ (hA j),
      probReal_compl_eq_one_sub (hA j), smul_eq_mul, smul_eq_mul]
  unfold oneObsMinSuccess
  simp_rw [key]
  rw [sum_split k]
  have hrest : ∑ j ∈ univ.erase k, (1 / (N : ℝ)) *
      ((1 - (P j).real (A j)) * (if j = k then 1 else 0) +
        (P j).real (A j) * (if j = k then 0 else 1 / ((N : ℝ) - 1))) =
      (1 / (N : ℝ)) * (∑ j ∈ univ.erase k, (P j).real (A j)) / ((N : ℝ) - 1) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [if_neg (ne_of_mem_erase hj), if_neg (ne_of_mem_erase hj)]
    ring
  rw [hrest]
  rw [if_pos rfl, if_pos rfl]
  field_simp
  ring

/-- Corollary 1.1, strict form: if `A k` has the smallest probability the success
probability exceeds `1/N`. -/
theorem corollary_1_1_gt {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*}
    [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    (A : ∀ j, Set (Ω j)) (hA : ∀ j, MeasurableSet (A j)) (k : Fin N)
    (hmin : ∀ j, j ≠ k → (P k).real (A k) < (P j).real (A j)) :
    1 / (N : ℝ) < oneObsMinSuccess P A k := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [corollary_1_1 hN P A hA k]
  have hne : (univ.erase k).Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ k := by
      by_contra h
      push Not at h
      have : Fintype.card (Fin N) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
      simp at this
      omega
    exact ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩
  have hlt : ∑ j ∈ univ.erase k, (P k).real (A k) <
      ∑ j ∈ univ.erase k, (P j).real (A j) :=
    sum_lt_sum_of_nonempty hne fun j hj => hmin j (ne_of_mem_erase hj)
  rw [sum_const, nsmul_eq_mul, card_erase_real] at hlt
  have havg : (P k).real (A k) < (∑ j ∈ univ.erase k, (P j).real (A j)) / ((N : ℝ) - 1) := by
    rw [lt_div_iff₀ hN1]
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  rw [mul_comm]
  calc 1 / (N : ℝ) = 1 * (1 / (N : ℝ)) := (one_mul _).symm
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      linarith

/-- Theorem 1 in decision-tree form: the same success probability, with the set
probabilities `p j` in place of `P_j(A_j)`. -/
theorem bcN_eq {N : ℕ} (hN : 2 ≤ N) (p : Fin N → ℝ) (k : Fin N) :
    bcN p k = (1 / (N : ℝ)) * (1 + p k - (∑ j ∈ univ.erase k, p j) / ((N : ℝ) - 1)) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold bcN
  simp only [Fintype.sum_bool, bern, if_true, Bool.false_eq_true, if_false]
  rw [sum_split k]
  have hrest : ∑ j ∈ univ.erase k,
      ((1 / (N : ℝ)) * p j * (if j = k then 1 else 0) +
        (1 / (N : ℝ)) * (1 - p j) * (if j = k then 0 else 1 / ((N : ℝ) - 1))) =
      (1 / (N : ℝ)) * (∑ j ∈ univ.erase k, (1 - p j)) / ((N : ℝ) - 1) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [if_neg (ne_of_mem_erase hj), if_neg (ne_of_mem_erase hj)]
    ring
  rw [hrest, sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_real]
  rw [if_pos rfl, if_pos rfl]
  field_simp
  ring

/-- The worked example after Theorem 1: probabilities `0.8, 0.4, 0.2` give success `0.5`. -/
theorem example_theorem_1 : bcN ![(0.8 : ℝ), 0.4, 0.2] 0 = 0.5 := by
  simp [bcN, Fin.sum_univ_three, bern]
  norm_num

/-! ## Two sets: Sections II and IV -/

theorem bc_eq (a b : ℝ) : bc a b = (1 / 2) * (1 + a - b) := by
  simp [bc, bcN, Fin.sum_univ_two, pr2, bern]
  ring

/-- Theorem 2, Stay on Success with two observations and a fair-coin tie-break. -/
theorem theorem_2_stay (a b : ℝ) : stay a b (1 / 2) = (1 / 2) * (1 + a - b) := by
  simp [stay, Fin.sum_univ_two, pr2, bern, hit, other]
  ring

/-- Theorem 2, Switch on Failure with two observations and a fair-coin tie-break. -/
theorem theorem_2_switch (a b : ℝ) :
    switch a b (1 / 2) = 1 / 2 + (1 / 4) * (a - b) * (1 + a + b) := by
  simp [switch, Fin.sum_univ_two, pr2, bern, hit, other]
  ring

/-- Section II: with `a > b`, two-observation Switch on Failure beats Stay on Success exactly
when `a + b > 1`. -/
theorem switch_gt_stay_iff (a b : ℝ) (hab : b < a) :
    stay a b (1 / 2) < switch a b (1 / 2) ↔ 1 < a + b := by
  rw [theorem_2_stay, theorem_2_switch]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Strategy 3: two Blackwell-Cover guesses with a coin for disagreement succeed with the
same probability as one guess. -/
theorem strategy_3 (a b : ℝ) : twoGuesses (bc a b) = bc a b := by
  rw [bc_eq]
  simp [twoGuesses, bern]
  ring

/-- Theorem 3: three observations from one equiprobably chosen set, majority rule. -/
theorem theorem_3 (a b : ℝ) :
    threeMajority a b =
      (1 / 2) * (a ^ 3 + 3 * a ^ 2 * (1 - a) + (1 - b) ^ 3 + 3 * (1 - b) ^ 2 * b) := by
  simp [threeMajority, Fin.sum_univ_two, pr2, bern, hit, other]
  ring

/-- Corollary 3.1: stopping after two agreeing observations gives the Theorem 3 value. -/
theorem corollary_3_1 (a b : ℝ) :
    threeStopEarly a b = threeMajority a b ∧
      threeStopEarly a b = (1 / 2) * (3 * a ^ 2 - 2 * a ^ 3 + (1 - b) ^ 2 * (1 + 2 * b)) := by
  have h : threeStopEarly a b =
      (1 / 2) * (3 * a ^ 2 - 2 * a ^ 3 + (1 - b) ^ 2 * (1 + 2 * b)) := by
    simp [threeStopEarly, Fin.sum_univ_two, pr2, bern, hit, other]
    ring
  refine ⟨?_, h⟩
  rw [h, theorem_3]
  ring

/-- Theorem 4: Stay on Success with a Blackwell-Cover tie-break. -/
theorem theorem_4 (a b : ℝ) :
    stay a b (bc a b) =
      (1 / 2) * (a ^ 2 + (1 - b) ^ 2 + (a * (1 - a) + b * (1 - b)) * (1 + a - b)) := by
  rw [bc_eq]
  simp [stay, Fin.sum_univ_two, pr2, bern, hit, other]
  ring

/-- Theorem 5: Switch on Failure with a Blackwell-Cover tie-break. -/
theorem theorem_5 (a b : ℝ) :
    switch a b (bc a b) = (1 / 4) * (1 + a - b) ^ 2 * (2 - (a - b)) := by
  rw [bc_eq]
  simp [switch, Fin.sum_univ_two, pr2, bern, hit, other]
  ring

/-- Corollary 4.1: Stay on Success with a Blackwell-Cover tie-break dominates the three-
observation majority rule of Theorem 3; the gap is `(a - b)(1 - (a + b))² / 2`. -/
theorem corollary_4_1 (a b : ℝ) (hab : b ≤ a) :
    threeMajority a b ≤ stay a b (bc a b) ∧
      stay a b (bc a b) - threeMajority a b = (1 / 2) * (a - b) * (1 - (a + b)) ^ 2 := by
  have h : stay a b (bc a b) - threeMajority a b = (1 / 2) * (a - b) * (1 - (a + b)) ^ 2 := by
    rw [theorem_4, theorem_3]
    ring
  refine ⟨?_, h⟩
  have : 0 ≤ (1 / 2) * (a - b) * (1 - (a + b)) ^ 2 := by
    have := sq_nonneg (1 - (a + b))
    have : 0 ≤ a - b := by linarith
    positivity
  linarith

/-- Corollary 5.1: with three observations, Switch on Failure dominates Stay on Success; the
gap is `(a - b)(a + b - 1)² / 4`. -/
theorem corollary_5_1 (a b : ℝ) (hab : b ≤ a) :
    stay a b (bc a b) ≤ switch a b (bc a b) ∧
      switch a b (bc a b) - stay a b (bc a b) = (1 / 4) * (a - b) * (a + b - 1) ^ 2 := by
  have h : switch a b (bc a b) - stay a b (bc a b) = (1 / 4) * (a - b) * (a + b - 1) ^ 2 := by
    rw [theorem_5, theorem_4]
    ring
  refine ⟨?_, h⟩
  have : 0 ≤ (1 / 4) * (a - b) * (a + b - 1) ^ 2 := by
    have : 0 ≤ a - b := by linarith
    positivity
  linarith

/-! ## Trifecta (Sections I and III) -/

theorem bcN_three (a b c : ℝ) :
    bcN (pr3 a b c) 0 = (1 / 3) * (1 + a - (b + c) / 2) := by
  simp [bcN, Fin.sum_univ_three, pr3, bern]
  ring

/-- Section I: the straightforward one-observation trifecta strategy. -/
theorem trifecta_naive (a b c : ℝ) :
    trifectaNaive a b c = (1 / 6) * (1 + a - (b + c) / 2) := by
  rw [trifectaNaive, bcN_three]
  ring

/-- Section I: the better one-observation trifecta strategy. -/
theorem trifecta_one (a b c : ℝ) : trifectaOne a b c = (1 / 6) * (1 + a - c) := by
  simp [trifectaOne, Fin.sum_univ_three, pr3, bern]
  ring

/-- Section III: the two-observation trifecta strategy. -/
theorem trifecta_two (a b c : ℝ) :
    trifectaTwo a b c = ((1 - c) * (1 + 2 * a - b) + a * b) / 6 := by
  simp [trifectaTwo, Fin.sum_univ_three, pr3, bern, bc_eq]
  ring

/-- Sections I and III: for `1 ≥ a > b > c ≥ 0` the strategies are strictly ordered
`1/6 < naive < one observation < two observations`. -/
theorem trifecta_chain (a b c : ℝ) (hc : 0 ≤ c) (hbc : c < b) (hab : b < a)
    (ha : a ≤ 1) :
    1 / 6 < trifectaNaive a b c ∧ trifectaNaive a b c < trifectaOne a b c ∧
      trifectaOne a b c < trifectaTwo a b c := by
  rw [trifecta_naive, trifecta_one, trifecta_two]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_pos (by linarith : (0 : ℝ) < a) (sub_pos.mpr hbc),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) (sub_pos.mpr hab).le]

/-! ## From i.i.d. observations to the decision trees -/

open Classical in
/-- `m` i.i.d. observations from a probability measure `μ`: the expectation of any function of
the in/out pattern of the observations with respect to `s` is the decision-tree sum with
weights `bern (μ s)`. This is the step that turns the strategies on arbitrary probability
spaces into the Bernoulli trees used in Sections II to IV. -/
theorem iid_pattern {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    ∫ x, g (fun i => decide (x i ∈ s)) ∂(Measure.pi fun _ : Fin m => μ) =
      ∑ o : Fin m → Bool, g o * ∏ i, bern (μ.real s) (o i) := by
  set S : (Fin m → Bool) → Set (Fin m → Ω) :=
    fun o => Set.pi Set.univ fun i => if o i then s else sᶜ with hS
  have hSm : ∀ o, MeasurableSet (S o) := by
    intro o
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact hs
    · exact hs.compl
  have hpt : ∀ x : Fin m → Ω, g (fun i => decide (x i ∈ s)) =
      ∑ o : Fin m → Bool, g o * (S o).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    have hmem : ∀ o, x ∈ S o ↔ (fun i => decide (x i ∈ s)) = o := by
      intro o
      simp only [hS, Set.mem_pi, Set.mem_univ, true_implies, funext_iff]
      refine forall_congr' fun i => ?_
      cases o i <;> simp
    rw [sum_eq_single (fun i => decide (x i ∈ s))]
    · rw [Set.indicator_of_mem ((hmem _).mpr rfl), mul_one]
    · intro o _ ho
      rw [Set.indicator_of_notMem (fun h => ho ((hmem o).mp h).symm), mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  simp_rw [hpt]
  rw [integral_finsetSum _ fun o _ =>
    ((integrable_const (1 : ℝ)).indicator (hSm o)).const_mul (g o)]
  refine sum_congr rfl fun o _ => ?_
  rw [integral_const_mul, integral_indicator_const _ (hSm o), smul_eq_mul, mul_one]
  congr 1
  rw [measureReal_def, hS, Measure.pi_pi, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  cases o i
  · simp [bern, measureReal_def, prob_compl_eq_one_sub hs,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  · simp [bern, measureReal_def]

theorem sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ o, f o = ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
      f (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => Bool).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => Bool).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => Bool).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun z => ?_
  rw [Fintype.sum_unique]
  rfl

open Classical in
/-- Theorem 3 on arbitrary probability spaces: choose `A₁` or `A₂` with probability `1/2`, draw
three i.i.d. points from its space, name the chosen set if at least two points lie in it and
the other set otherwise. The success probability (naming `A₁`) is the Theorem 3 formula with
`a = P₁(A₁)`, `b = P₂(A₂)`. -/
theorem theorem_3_measure {Ω : Fin 2 → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)] (A : ∀ t, Set (Ω t))
    (hA : ∀ t, MeasurableSet (A t)) :
    ∑ t : Fin 2, (1 / 2 : ℝ) *
        ∫ x, (if 2 ≤ ∑ i, (decide (x i ∈ A t)).toNat then hit t else hit (other t))
          ∂(Measure.pi fun _ : Fin 3 => P t) =
      (1 / 2) * ((P 0).real (A 0) ^ 3 + 3 * (P 0).real (A 0) ^ 2 * (1 - (P 0).real (A 0)) +
        (1 - (P 1).real (A 1)) ^ 3 + 3 * (1 - (P 1).real (A 1)) ^ 2 * (P 1).real (A 1)) := by
  have e : ∀ t : Fin 2,
      ∫ x, (if 2 ≤ ∑ i, (decide (x i ∈ A t)).toNat then hit t else hit (other t))
          ∂(Measure.pi fun _ : Fin 3 => P t) =
        ∑ o : Fin 3 → Bool, (if 2 ≤ ∑ i, (o i).toNat then hit t else hit (other t)) *
          ∏ i, bern ((P t).real (A t)) (o i) := fun t =>
    iid_pattern (P t) (hA t) fun o => if 2 ≤ ∑ i, (o i).toNat then hit t else hit (other t)
  rw [Fin.sum_univ_two, e, e, sum_fin3_bool, sum_fin3_bool]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ, bern, hit, other]
  ring

/-- Theorem 5 on arbitrary probability spaces: Switch on Failure with a Blackwell-Cover
tie-break. Choose `t` uniformly and draw `x₁ ∼ P t`; the second point is drawn from the same
space if `x₁ ∈ A t` and from the other space otherwise; the second target set is named if the
second point lies in it, otherwise the Theorem 1 guess (a further observation) decides. -/
theorem theorem_5_measure_arch {Ω : Fin 2 → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)] (A : ∀ t, Set (Ω t))
    (hA : ∀ t, MeasurableSet (A t)) :
    ∑ t : Fin 2, (1 / 2 : ℝ) *
        ∫ x₁, ((A t).indicator (fun _ =>
            ∫ x₂, ((A t).indicator (fun _ => hit t) x₂ +
              (A t)ᶜ.indicator (fun _ => oneObsSuccess P A 0) x₂) ∂(P t)) x₁ +
          (A t)ᶜ.indicator (fun _ =>
            ∫ x₂, ((A (other t)).indicator (fun _ => hit (other t)) x₂ +
              (A (other t))ᶜ.indicator (fun _ => oneObsSuccess P A 0) x₂) ∂(P (other t))) x₁)
          ∂(P t) =
      (1 / 4) * (1 + (P 0).real (A 0) - (P 1).real (A 1)) ^ 2 *
        (2 - ((P 0).real (A 0) - (P 1).real (A 1))) := by
  have h1 := theorem_1 (le_refl 2) P A hA 0
  have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, sum_singleton] at h1
  simp_rw [integral_two_values _ (hA _)]
  rw [Fin.sum_univ_two,
    show (P (other 0)).real (A (other 0)) = (P 1).real (A 1) from rfl,
    show (P (other 1)).real (A (other 1)) = (P 0).real (A 0) from rfl, h1]
  simp only [hit, other]
  norm_num
  ring

end Stein2026BC

open Finset MeasureTheory Classical

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Stein2026BC in
theorem solution {Ω : Fin 2 → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)] (A : ∀ t, Set (Ω t))
    (hA : ∀ t, MeasurableSet (A t)) :
    ∑ t : Fin 2, (1 / 2 : ℝ) *
        ∫ x₁, ((A t).indicator (fun _ =>
            ∫ x₂, ((A t).indicator (fun _ => hit t) x₂ +
              (A t)ᶜ.indicator (fun _ => oneObsSuccess P A 0) x₂) ∂(P t)) x₁ +
          (A t)ᶜ.indicator (fun _ =>
            ∫ x₂, ((A (other t)).indicator (fun _ => hit (other t)) x₂ +
              (A (other t))ᶜ.indicator (fun _ => oneObsSuccess P A 0) x₂) ∂(P (other t))) x₁)
          ∂(P t) =
      (1 / 4) * (1 + (P 0).real (A 0) - (P 1).real (A 1)) ^ 2 *
        (2 - ((P 0).real (A 0) - (P 1).real (A 1))) := by
  apply Stein2026BC.theorem_5_measure_arch <;> assumption
