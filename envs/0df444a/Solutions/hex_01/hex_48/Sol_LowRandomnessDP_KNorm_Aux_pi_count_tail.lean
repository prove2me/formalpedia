-- Prove2me | solution 1 for LowRandomnessDP.KNorm.Aux.pi_count_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:21.262056+00:00
-- url     : https://prove2.me/submissions/7274d6a1-f869-432e-9884-f523721350c8

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_PRB

theorem choose_bound (s t : ℕ) (ht : 0 < t) (p : ℝ) (hp : 0 ≤ p) :
    (s.choose t : ℝ) * p ^ t ≤ (Real.exp 1 * s * p / t) ^ t := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hfac : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast t.factorial_pos
  have h1 : (s.choose t : ℝ) ≤ (s : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t s
  have h2 : (t : ℝ) ^ t / t.factorial ≤ Real.exp t := Real.pow_div_factorial_le_exp (t : ℝ) htpos.le t
  have h3 : (1 : ℝ) / t.factorial ≤ Real.exp 1 ^ t / (t : ℝ) ^ t := by
    rw [← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hfac (by positivity)]
    rw [div_le_iff₀ hfac] at h2
    linarith
  calc (s.choose t : ℝ) * p ^ t ≤ (s : ℝ) ^ t / t.factorial * p ^ t :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (s : ℝ) ^ t * p ^ t * (1 / t.factorial) := by ring
    _ ≤ (s : ℝ) ^ t * p ^ t * (Real.exp 1 ^ t / (t : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1 * s * p / t) ^ t := by rw [div_pow, mul_pow, mul_pow]; ring

end LRDP_PRB

theorem solution {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (s t : ℕ) (ht : 0 < t) (p : ℝ) (hp : 0 ≤ p) (hμA : μ A ≤ ENNReal.ofReal p) :
    Measure.pi (fun _ : Fin s => μ) {ω | t ≤ {i : Fin s | ω i ∈ A}.ncard} ≤
      ENNReal.ofReal ((Real.exp 1 * s * p / t) ^ t) := by
  classical
  let E : Finset (Fin s) → Set (Fin s → α) := fun I =>
    Set.pi Set.univ (fun i => if i ∈ I then A else Set.univ)
  have hsub : {ω : Fin s → α | t ≤ {i : Fin s | ω i ∈ A}.ncard} ⊆
      ⋃ I ∈ (Finset.univ : Finset (Fin s)).powersetCard t, E I := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have hc : {i : Fin s | ω i ∈ A}.ncard = (Finset.univ.filter (fun i => ω i ∈ A)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
    rw [hc] at hω
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hω
    simp only [Set.mem_iUnion]
    refine ⟨I, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hIcard⟩
    · simp only [E, Set.mem_pi, Set.mem_univ, true_implies]
      intro i
      split_ifs with hi
      · have := hIsub hi; simpa using this
      · trivial
  have hE : ∀ I ∈ (Finset.univ : Finset (Fin s)).powersetCard t,
      Measure.pi (fun _ : Fin s => μ) (E I) ≤ ENNReal.ofReal p ^ t := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    simp only [E]
    rw [Measure.pi_pi]
    have : ∀ i, μ (if i ∈ I then A else Set.univ) = if i ∈ I then μ A else 1 := by
      intro i; split_ifs <;> simp
    simp only [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hI.2]
    exact pow_le_pow_left₀ (by positivity) hμA t
  calc Measure.pi (fun _ : Fin s => μ) {ω | t ≤ {i : Fin s | ω i ∈ A}.ncard}
      ≤ Measure.pi (fun _ : Fin s => μ) (⋃ I ∈ (Finset.univ : Finset (Fin s)).powersetCard t, E I) :=
        measure_mono hsub
    _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin s)).powersetCard t, Measure.pi (fun _ : Fin s => μ) (E I) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin s)).powersetCard t, ENNReal.ofReal p ^ t :=
        Finset.sum_le_sum hE
    _ = ENNReal.ofReal ((s.choose t : ℝ) * p ^ t) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp]
        simp
    _ ≤ ENNReal.ofReal ((Real.exp 1 * s * p / t) ^ t) :=
        ENNReal.ofReal_le_ofReal (LRDP_PRB.choose_bound s t ht p hp)
