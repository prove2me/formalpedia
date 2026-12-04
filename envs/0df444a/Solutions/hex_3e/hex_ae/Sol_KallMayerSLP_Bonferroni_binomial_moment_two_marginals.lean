-- Prove2me | solution 1 for KallMayerSLP.Bonferroni.binomial_moment_two_marginals
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:53:07.25265+00:00
-- url     : https://prove2.me/submissions/5409820d-6892-4171-86b5-2d50e8ab448e

import Mathlib
import Definitions.hex_47.hex_74.Def_KallMayerSLP_Bonferroni_binomialMoment
import Definitions.hex_2b.hex_e3.Def_KallMayerSLP_Bonferroni_lowerEvent
import Definitions.hex_4a.hex_91.Def_KallMayerSLP_Bonferroni_exceedanceEvent
import Definitions.hex_a9.hex_65.Def_KallMayerSLP_Bonferroni_marginalCDF
import Definitions.hex_fa.hex_dc.Def_KallMayerSLP_Bonferroni_bivariateCDF

open MeasureTheory KallMayerSLP.Bonferroni

lemma kmb2_sum_powersetCard_two {r : ℕ} (g : Finset (Fin r) → ℝ) :
    ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin r)), g I =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2), g {p.1, p.2} := by
  symm
  refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin r))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [Finset.mem_powersetCard, Finset.card_pair hp.ne]
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin r)) := h ▸ by simp
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin r)) := h ▸ by simp
    have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin r)) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rw [Fin.lt_def] at hp hq
    ext <;> simp only [Fin.ext_iff] at h1 h2 h3 ⊢ <;> omega
  · intro I hI
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hI
    obtain ⟨_, a, b, hab, rfl⟩ := hI
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), by simp [h], rfl⟩
    · exact ⟨(b, a), by simp [h], Finset.pair_comm _ _⟩
  · intro p hp; rfl

lemma kmb2_sum_pair_add {r : ℕ} (f : Fin r → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2), (f p.1 + f p.2) =
      ((r : ℝ) - 1) * ∑ i, f i := by
  rw [Finset.sum_add_distrib]
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2), f p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1), f p.1 := by
    refine Finset.sum_equiv (Equiv.prodComm _ _) ?_ ?_
    · intro p; simp
    · intro p _; rfl
  rw [hswap, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j : Fin r, ((if i < j then f i else 0) + if j < i then f i else 0) =
      f i - if i = j then f i else 0 := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (ξ : Ω → Fin r → ℝ) (hξ : Measurable ξ) (x : Fin r → ℝ) :
    (∀ i j, μ.real (exceedanceEvent ξ x i ∩ exceedanceEvent ξ x j) =
      1 - μ.real (lowerEvent ξ x i) - μ.real (lowerEvent ξ x j) +
        μ.real (lowerEvent ξ x i ∩ lowerEvent ξ x j)) ∧
    (∀ i, μ.real (lowerEvent ξ x i) = marginalCDF μ ξ i (x i)) ∧
    (∀ i j, μ.real (lowerEvent ξ x i ∩ lowerEvent ξ x j) = bivariateCDF μ ξ i j (x i) (x j)) ∧
    binomialMoment μ (exceedanceEvent ξ x) 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        μ.real (exceedanceEvent ξ x p.1 ∩ exceedanceEvent ξ x p.2) ∧
    ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        μ.real (exceedanceEvent ξ x p.1 ∩ exceedanceEvent ξ x p.2) =
      (r.choose 2 : ℝ) - ((r : ℝ) - 1) * ∑ i, marginalCDF μ ξ i (x i) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          bivariateCDF μ ξ p.1 p.2 (x p.1) (x p.2) := by
  have hA : ∀ i, MeasurableSet (lowerEvent ξ x i) := fun i =>
    measurableSet_le ((measurable_pi_apply i).comp hξ) measurable_const
  have h1 : ∀ i j, μ.real (exceedanceEvent ξ x i ∩ exceedanceEvent ξ x j) =
      1 - μ.real (lowerEvent ξ x i) - μ.real (lowerEvent ξ x j) +
        μ.real (lowerEvent ξ x i ∩ lowerEvent ξ x j) := by
    intro i j
    have hc : exceedanceEvent ξ x i ∩ exceedanceEvent ξ x j =
        (lowerEvent ξ x i ∪ lowerEvent ξ x j)ᶜ := by
      ext ω; simp [exceedanceEvent, lowerEvent]
    rw [hc, probReal_compl_eq_one_sub ((hA i).union (hA j))]
    have := measureReal_union_add_inter (μ := μ) (s := lowerEvent ξ x i) (hA j)
    linarith
  have h2 : ∀ i, μ.real (lowerEvent ξ x i) = marginalCDF μ ξ i (x i) := fun i => rfl
  have h3 : ∀ i j, μ.real (lowerEvent ξ x i ∩ lowerEvent ξ x j) =
      bivariateCDF μ ξ i j (x i) (x j) := fun i j => rfl
  have h4 : binomialMoment μ (exceedanceEvent ξ x) 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        μ.real (exceedanceEvent ξ x p.1 ∩ exceedanceEvent ξ x p.2) := by
    unfold binomialMoment
    rw [kmb2_sum_powersetCard_two]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hcard : ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).card : ℝ) =
      (r.choose 2 : ℝ) := by
    have := kmb2_sum_powersetCard_two (r := r) (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    exact this.symm
  have hsum := kmb2_sum_pair_add (fun i => marginalCDF μ ξ i (x i))
  simp only [h1, h2, h3]
  have : ∀ p : Fin r × Fin r, 1 - marginalCDF μ ξ p.1 (x p.1) - marginalCDF μ ξ p.2 (x p.2) +
      bivariateCDF μ ξ p.1 p.2 (x p.1) (x p.2) = 1 - (marginalCDF μ ξ p.1 (x p.1) +
        marginalCDF μ ξ p.2 (x p.2)) + bivariateCDF μ ξ p.1 p.2 (x p.1) (x p.2) := fun p => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, Finset.sum_const,
    nsmul_eq_mul, mul_one, hcard]
