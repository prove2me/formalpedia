-- Prove2me | solution 1 for CyclicForrelation.Even.biased_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:06.654157+00:00
-- url     : https://prove2.me/submissions/6d6ea740-2ea4-44a8-aee2-23357dbfebac

import Theorems.hex_f4.hex_50.Thm_CyclicForrelation_Even_biased_fixed_queries_bound
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity
import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even.Aux_blb

open CyclicForrelation.Even

theorem weight_nonneg (ε : ℝ) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ 1) (σ b : Bool) :
    0 ≤ (1 + 4 * ε * signValue σ * signValue b) / 2 := by
  cases σ <;> cases b <;> simp only [signValue] <;> norm_num <;> linarith

theorem weight_sum_B (n : ℕ) (ε : ℝ) (σ : Bool) :
    ∑ B : Cube n → Bool, ∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2 = 1 := by
  classical
  rw [← Fintype.prod_sum (fun (_ : Cube n) (b : Bool) => (1 + 4 * ε * signValue σ * signValue b) / 2)]
  apply Finset.prod_eq_one
  intro y _
  rw [Fintype.sum_bool]
  cases σ <;> simp only [signValue, if_true, if_false, Bool.false_eq_true] <;> ring

theorem weight_sum_BS (n : ℕ) (ε : ℝ) :
    ∑ B : Cube n → Bool, ∑ σ : Bool, ∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2 = 2 := by
  rw [Finset.sum_comm, Fintype.sum_bool, weight_sum_B, weight_sum_B]
  norm_num

end CyclicForrelation.Even.Aux_blb

open CyclicForrelation.Even CyclicForrelation.Even.Aux_blb MeasureTheory

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hεN : 3 ≤ (cubeSize n : ℝ) * ε ^ 2) (q : ℕ) (hq : Achievable n (2 * m) ε (2 / 3) q) :
    (cubeSize n : ℝ) ^ (m - 1) ≤ 576 * ε ^ 2 * ((q : ℝ) / m) ^ m := by
  classical
  obtain ⟨A, hcost, hest⟩ := hq
  let _ : MeasurableSpace A.Seed := A.seedMeasurable
  have : IsProbabilityMeasure A.law := A.probability
  have hε4 : 4 * ε ≤ 1 := by linarith
  have hNpos : (0 : ℝ) < (cubeSize n : ℝ) := by
    have h : 0 < cubeSize n := by unfold cubeSize; positivity
    exact_mod_cast h
  have hPpos : (0 : ℝ) < (cubeSize n : ℝ) ^ (m - 1) := pow_pos hNpos _
  -- the weights
  obtain ⟨w, hw⟩ : ∃ w : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) ×
      (Cube n → Bool) × Bool → ℝ,
      w = fun ω => ∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2 :=
    ⟨_, rfl⟩
  have hw0 : ∀ ω, 0 ≤ w ω := by
    intro ω; rw [hw]
    exact Finset.prod_nonneg (fun y _ => weight_nonneg ε hε.le hε4 _ _)
  set c : ℝ := (Fintype.card ((Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool)) : ℝ)
    with hc
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hwsum : ∑ ω, w ω = 2 * c := by
    rw [hw]
    simp only [Fintype.sum_prod_type]
    simp only [weight_sum_BS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
      Fintype.card_prod]
    push_cast
    ring
  set K : ℝ := (7 / 12 + 2 * ε * Real.sqrt (((q : ℝ) / m) ^ m / (cubeSize n : ℝ) ^ (m - 1))) *
    (2 * c) with hK
  -- success events
  obtain ⟨E, hE⟩ : ∃ E : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) ×
      (Cube n → Bool) × Bool → Set A.Seed, E = fun ω =>
      {s | |runAlgorithm A (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2) s -
        traceTarget n (2 * m) (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)| ≤ ε} :=
    ⟨_, rfl⟩
  have hmeas : ∀ ω, MeasurableSet (E ω) := by
    intro ω; rw [hE]; exact (hest _).1
  have hlow : ∀ ω, ENNReal.ofReal (2 / 3) ≤ A.law (E ω) := by
    intro ω; rw [hE]; exact (hest _).2
  -- per-seed bound
  have hpt : ∀ s : A.Seed,
      ∑ ω, ENNReal.ofReal (w ω) * (E ω).indicator (1 : A.Seed → ENNReal) s ≤ ENNReal.ofReal K := by
    intro s
    have hb := biased_fixed_queries_bound n m hm ε hε hε8 hεN q (A.queries s) (hcost s) (A.output s)
    have heq : ∀ ω, ENNReal.ofReal (w ω) * (E ω).indicator (1 : A.Seed → ENNReal) s =
        ENNReal.ofReal ((∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
          (if |A.output s ((A.queries s).map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (plantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε then 1 else 0)) := by
      intro ω
      by_cases h : s ∈ E ω
      · have h' : |A.output s ((A.queries s).map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (plantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε := by
          rw [hE] at h; exact h
        rw [Set.indicator_of_mem h, if_pos h', hw]
        simp
      · have h' : ¬ |A.output s ((A.queries s).map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (plantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε := by
          intro h''; apply h; rw [hE]; exact h''
        rw [Set.indicator_of_notMem h, if_neg h']
        simp
    rw [Finset.sum_congr rfl (fun ω _ => heq ω)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => mul_nonneg
      (Finset.prod_nonneg (fun y _ => weight_nonneg ε hε.le hε4 _ _)) (by split_ifs <;> norm_num))]
    exact ENNReal.ofReal_le_ofReal hb
  have hsum : ∑ ω, ENNReal.ofReal (w ω) * A.law (E ω) =
      ∫⁻ s, ∑ ω, ENNReal.ofReal (w ω) * (E ω).indicator (1 : A.Seed → ENNReal) s ∂A.law := by
    rw [lintegral_finsetSum _ (fun ω _ => (measurable_one.indicator (hmeas ω)).const_mul _)]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [lintegral_const_mul _ (measurable_one.indicator (hmeas ω)), lintegral_indicator_one (hmeas ω)]
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hchain : ENNReal.ofReal (2 / 3 * (2 * c)) ≤ ENNReal.ofReal K := by
    calc ENNReal.ofReal (2 / 3 * (2 * c)) = ∑ ω, ENNReal.ofReal (w ω) * ENNReal.ofReal (2 / 3) := by
          rw [← hwsum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
            mul_nonneg (by norm_num) (hw0 ω))]
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [mul_comm, ENNReal.ofReal_mul (hw0 ω)]
      _ ≤ ∑ ω, ENNReal.ofReal (w ω) * A.law (E ω) :=
          Finset.sum_le_sum (fun ω _ => by gcongr; exact hlow ω)
      _ = _ := hsum
      _ ≤ ∫⁻ _s, ENNReal.ofReal K ∂A.law := lintegral_mono hpt
      _ = ENNReal.ofReal K := by rw [lintegral_const, measure_univ, mul_one]
  rw [ENNReal.ofReal_le_ofReal_iff hK0] at hchain
  -- arithmetic
  set R : ℝ := ((q : ℝ) / m) ^ m / (cubeSize n : ℝ) ^ (m - 1) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have h1 : 1 / 24 ≤ ε * Real.sqrt R := by
    rw [hK] at hchain
    nlinarith
  have h2 : (1 / 24) ^ 2 ≤ (ε * Real.sqrt R) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num) h1
  rw [mul_pow, Real.sq_sqrt hR0, hR] at h2
  rw [mul_div_assoc', le_div_iff₀ hPpos] at h2
  nlinarith
