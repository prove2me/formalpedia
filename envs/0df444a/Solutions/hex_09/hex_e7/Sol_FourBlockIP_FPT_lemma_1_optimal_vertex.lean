-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_1_optimal_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:58:24.33113+00:00
-- url     : https://prove2.me/submissions/70a64f52-acd3-42d4-81a7-53861c17fa4d

import Mathlib

open Finset

namespace L1V

lemma sum_dite_subtype {ι : Type} [Fintype ι] {M : Type} [AddCommMonoid M] [Module ℝ M]
    (p : ι → Prop) [DecidablePred p] (w : {i // p i} → ℝ) (g : ι → M) :
    ∑ i, (if h : p i then w ⟨i, h⟩ else 0) • g i = ∑ e : {i // p i}, w e • g e := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h2 : ∑ e : {i // ¬ p i}, (if h : p e.1 then w ⟨e.1, h⟩ else 0) • g e.1 = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [dif_neg e.2, zero_smul]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  rw [dif_pos e.2]

lemma reduce_step {ι : Type} [Fintype ι] (lam μ : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsupp : ∀ i, lam i = 0 → μ i = 0) (hneg : ∃ i, μ i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ lam i + t * μ i) ∧ ∃ j, lam j ≠ 0 ∧ lam j + t * μ j = 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hneg
  have hN : (univ.filter (fun i => μ i < 0)).Nonempty := ⟨i0, by simp [hi0]⟩
  obtain ⟨j, hjN, hjmin⟩ := Finset.exists_min_image _ (fun i => lam i / (-μ i)) hN
  have hj : μ j < 0 := by simpa using hjN
  refine ⟨lam j / (-μ j), div_nonneg (hlam j) (by linarith), ?_, j, ?_, ?_⟩
  · intro i
    by_cases hi : μ i < 0
    · have := hjmin i (by simp [hi])
      have hpos : 0 < -μ i := by linarith
      rw [le_div_iff₀ hpos] at this
      nlinarith
    · push Not at hi
      have : 0 ≤ lam j / (-μ j) := div_nonneg (hlam j) (by linarith)
      nlinarith [hlam i]
  · intro h0
    have := hsupp j h0
    linarith
  · have hne : μ j ≠ 0 := by linarith
    field_simp
    ring

lemma not_affind_relation {ι : Type} [Fintype ι] {m : ℕ} (z : ι → Fin m → ℝ) (lam : ι → ℝ)
    (h : ¬ AffineIndependent ℝ (fun i : {i // lam i ≠ 0} => z i)) :
    ∃ μ : ι → ℝ, (∀ i, lam i = 0 → μ i = 0) ∧ ∑ i, μ i = 0 ∧ ∑ i, μ i • z i = 0 ∧
      ∃ i, μ i ≠ 0 := by
  classical
  rw [affineIndependent_iff] at h
  push Not at h
  obtain ⟨s, w, hw0, hwz, e, hes, hwe⟩ := h
  let w' : {i // lam i ≠ 0} → ℝ := fun e => if e ∈ s then w e else 0
  have hw'0 : ∑ e, w' e = 0 := by
    simp only [w']
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hw0
  have hw'z : ∑ e, w' e • z e = 0 := by
    simp only [w', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hwz
  refine ⟨fun i => if h : lam i ≠ 0 then w' ⟨i, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · have := sum_dite_subtype (fun i => lam i ≠ 0) w' (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at this
    rw [this, hw'0]
  · rw [sum_dite_subtype (fun i => lam i ≠ 0) w' z]
    exact hw'z
  · refine ⟨e.1, ?_⟩
    dsimp only
    rw [dif_pos e.2]
    simp only [w', if_pos hes]
    exact hwe

end L1V

open L1V in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (z : ι → Fin m → ℝ) (φ : ι → ℝ) (y : Fin m → ℝ)
    (hy : ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • z i = y) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • z i = y ∧
      AffineIndependent ℝ (fun i : {i // lam i ≠ 0} => z i) ∧
      ∀ lam' : ι → ℝ, (∀ i, 0 ≤ lam' i) → ∑ i, lam' i = 1 → ∑ i, lam' i • z i = y →
        ∑ i, lam i * φ i ≤ ∑ i, lam' i * φ i := by
  classical
  set K : Set (ι → ℝ) := {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • z i = y}
    with hK
  set f : (ι → ℝ) → ℝ := fun lam => ∑ i, lam i * φ i with hf
  have hfc : Continuous f := by
    simp only [hf]; fun_prop
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have e1 : IsClosed {lam : ι → ℝ | ∀ i, 0 ≤ lam i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have e2 : IsClosed {lam : ι → ℝ | ∑ i, lam i = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have e3 : IsClosed {lam : ι → ℝ | ∑ i, lam i • z i = y} :=
        isClosed_eq (by fun_prop) continuous_const
      exact e1.inter (e2.inter e3)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, ?_⟩
      rintro lam ⟨h0, h1, -⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 i)]
      rw [← h1]
      exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  obtain ⟨lam0, hlam0K, hlam0min⟩ := hKc.exists_isMinOn hy hfc.continuousOn
  -- strong induction on support size
  have key : ∀ n : ℕ, ∀ lam : ι → ℝ, lam ∈ K → IsMinOn f K lam →
      (univ.filter (fun i => lam i ≠ 0)).card = n →
      ∃ lam' : ι → ℝ, lam' ∈ K ∧ IsMinOn f K lam' ∧
        AffineIndependent ℝ (fun i : {i // lam' i ≠ 0} => z i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro lam hlamK hlammin hcard
    by_cases hA : AffineIndependent ℝ (fun i : {i // lam i ≠ 0} => z i)
    · exact ⟨lam, hlamK, hlammin, hA⟩
    obtain ⟨μ, hμs, hμ0, hμz, i1, hi1⟩ := not_affind_relation z lam hA
    obtain ⟨h0, h1, hz⟩ := hlamK
    -- choose sign
    obtain ⟨ν, hνs, hν0, hνz, hνi, hνφ⟩ : ∃ ν : ι → ℝ, (∀ i, lam i = 0 → ν i = 0) ∧
        ∑ i, ν i = 0 ∧ ∑ i, ν i • z i = 0 ∧ (∃ i, ν i ≠ 0) ∧ ∑ i, ν i * φ i ≤ 0 := by
      by_cases hs : ∑ i, μ i * φ i ≤ 0
      · exact ⟨μ, hμs, hμ0, hμz, ⟨i1, hi1⟩, hs⟩
      · refine ⟨-μ, fun i hi => by simp [hμs i hi], ?_, ?_, ⟨i1, by simpa using hi1⟩, ?_⟩
        · simp [Finset.sum_neg_distrib, hμ0]
        · simp [neg_smul, Finset.sum_neg_distrib, hμz]
        · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
          linarith
    have hneg : ∃ i, ν i < 0 := by
      by_contra hc
      push Not at hc
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc i)).1 hν0
      obtain ⟨i, hi⟩ := hνi
      exact hi (this i (Finset.mem_univ i))
    obtain ⟨t, ht0, htnn, j, hj0, hjt⟩ := reduce_step lam ν h0 hνs hneg
    set lam' : ι → ℝ := fun i => lam i + t * ν i with hlam'
    have hlam'K : lam' ∈ K := by
      refine ⟨htnn, ?_, ?_⟩
      · simp only [hlam', Finset.sum_add_distrib, ← Finset.mul_sum, hν0, h1]; ring
      · simp only [hlam', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
          hνz, hz, smul_zero, add_zero]
    have hflam' : f lam' ≤ f lam := by
      simp only [hf, hlam', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      nlinarith
    have hlam'min : IsMinOn f K lam' := by
      intro x hx
      exact le_trans hflam' (hlammin hx)
    have hsub : univ.filter (fun i => lam' i ≠ 0) ⊂ univ.filter (fun i => lam i ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, by simp [hj0], ?_⟩
        simp [hlam', hjt]
      · intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hi hl
        apply hi
        simp [hlam', hl, hνs i hl]
    exact ih _ (hcard ▸ Finset.card_lt_card hsub) lam' hlam'K hlam'min rfl
  obtain ⟨lam, ⟨h0, h1, hz⟩, hmin, hA⟩ := key _ lam0 hlam0K hlam0min rfl
  exact ⟨lam, h0, h1, hz, hA, fun lam' h0' h1' hz' => hmin ⟨h0', h1', hz'⟩⟩
