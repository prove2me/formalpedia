-- Prove2me | solution 1 for CompDesignBFM.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T01:01:00.871047+00:00
-- url     : https://prove2.me/submissions/4eb5d84c-25e2-448f-a8fe-225f3e9f9f83

import Mathlib
import Definitions.hex_4f.hex_72.Def_CompDesignBFM_smoothed

open CompDesignBFM

private lemma cdbfm35_coef (s t : ℕ) (q c : ℝ) (h : t ≤ s) :
    ((s : ℝ) + 1) * (q ^ t * (1 - q) ^ (s - t) * c) - ((s - t : ℕ) : ℝ) * (q ^ t * (1 - q) ^ (s - 1 - t) * c)
      = ((t : ℝ) + 1) * q ^ t * (1 - q) ^ (s - t) * c
        - ((s - t : ℕ) : ℝ) * q ^ (t + 1) * (1 - q) ^ (s - t - 1) * c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases k with _ | k
  · simp; ring
  · have h1 : t + (k + 1) - t = k + 1 := by omega
    have h2 : t + (k + 1) - 1 - t = k := by omega
    rw [h1, h2, Nat.add_sub_cancel]
    push_cast
    ring

private lemma cdbfm35_deriv (t k : ℕ) (c q : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (t + 1) * (1 - x) ^ k * c)
      (((t : ℝ) + 1) * q ^ t * (1 - q) ^ k * c - (k : ℝ) * q ^ (t + 1) * (1 - q) ^ (k - 1) * c) q := by
  have h1 := (hasDerivAt_pow (t + 1) q)
  have h2 := ((hasDerivAt_id q).const_sub 1).pow k
  have := (h1.mul h2).mul_const c
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply, id, Nat.add_sub_cancel]
  push_cast
  ring

theorem solution {n : ℕ} (v : Finset (Fin n) → ℝ) (hv0 : v ∅ = 0) (S : Finset (Fin n)) :
    ∑ i ∈ S, (CompDesignBFM.smoothed v S - CompDesignBFM.smoothed v (S.erase i)) = v S - CompDesignBFM.smoothed v S := by
  set F : Finset (Fin n) → ℝ → ℝ := fun S q =>
    ∑ T ∈ S.powerset, q ^ T.card * (1 - q) ^ (S.card - T.card) * v T with hF
  set G : ℝ → ℝ := fun q =>
    ∑ T ∈ S.powerset, q ^ (T.card + 1) * (1 - q) ^ (S.card - T.card) * v T with hG
  set g : ℝ → ℝ := fun q => ∑ T ∈ S.powerset,
    (((T.card : ℝ) + 1) * q ^ T.card * (1 - q) ^ (S.card - T.card) * v T
      - ((S.card - T.card : ℕ) : ℝ) * q ^ (T.card + 1) * (1 - q) ^ (S.card - T.card - 1) * v T) with hg
  have hsm : ∀ S, CompDesignBFM.smoothed v S = ∫ q in (0:ℝ)..1, F S q := fun _ => rfl
  have hint : ∀ S, IntervalIntegrable (F S) MeasureTheory.volume 0 1 :=
    fun S => smoothed_integrand_intervalIntegrable v S
  -- double counting
  have hswap : ∀ q : ℝ, ∑ i ∈ S, F (S.erase i) q
      = ∑ T ∈ S.powerset, ((S.card - T.card : ℕ) : ℝ) * (q ^ T.card * (1 - q) ^ (S.card - 1 - T.card) * v T) := by
    intro q
    have : ∀ i ∈ S, F (S.erase i) q = ∑ T ∈ (S.erase i).powerset,
        q ^ T.card * (1 - q) ^ (S.card - 1 - T.card) * v T := by
      intro i hi
      simp only [hF, Finset.card_erase_of_mem hi]
    rw [Finset.sum_congr rfl this]
    rw [Finset.sum_comm' (t' := S.powerset) (s' := fun T => S \ T)]
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hT)]
    · intro i T
      simp only [Finset.mem_powerset, Finset.mem_sdiff]
      constructor
      · rintro ⟨hi, hT⟩
        refine ⟨⟨hi, fun h => ?_⟩, hT.trans (Finset.erase_subset _ _)⟩
        exact (Finset.notMem_erase i S) (hT h)
      · rintro ⟨⟨hi, hiT⟩, hT⟩
        exact ⟨hi, fun x hx => Finset.mem_erase.2 ⟨fun h => hiT (h ▸ hx), hT hx⟩⟩
  have hpt : ∀ q : ℝ, ((S.card : ℝ) + 1) * F S q - ∑ i ∈ S, F (S.erase i) q = g q := by
    intro q
    rw [hswap, hF, hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    exact cdbfm35_coef _ _ _ _ (Finset.card_le_card (Finset.mem_powerset.1 hT))
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt G (g x) x := by
    intro x _
    exact HasDerivAt.fun_sum fun T _ => cdbfm35_deriv _ _ _ _
  have hgint : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hgint
  have hG1 : G 1 = v S := by
    simp only [hG]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T hT hne
      have : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hT, hne⟩)
      simp [Nat.sub_ne_zero_of_lt this]
    · intro h; exact absurd (Finset.mem_powerset_self S) h
  have hG0 : G 0 = 0 := by simp [hG]
  have key : ((S.card : ℝ) + 1) * CompDesignBFM.smoothed v S - ∑ i ∈ S, CompDesignBFM.smoothed v (S.erase i) = v S := by
    rw [hsm, ← intervalIntegral.integral_const_mul]
    simp only [hsm]
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hint _),
      ← intervalIntegral.integral_sub ((hint S).const_mul _)
        (Continuous.intervalIntegrable (by simp only [hF]; fun_prop) _ _)]
    simp only [hpt]
    rw [hFTC, hG1, hG0, sub_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
