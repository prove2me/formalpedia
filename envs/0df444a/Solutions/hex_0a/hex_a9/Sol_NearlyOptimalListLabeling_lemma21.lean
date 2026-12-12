-- Prove2me | solution 1 for NearlyOptimalListLabeling.lemma21
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @rainrat
-- created : 2026-12-12T00:58:40.161001+00:00
-- url     : https://prove2.me/submissions/fa506e83-9124-42d5-bee2-9ed6fa4bdc7a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b6.hex_1d.Thm_NearlyOptimalListLabeling_proposition23

open MeasureTheory
open NearlyOptimalListLabeling

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : ℕ} (Z : Fin s → Ω → ℝ)
    {A B C q : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : 4 * A ≤ B) (hB₁ : B ≤ 1)
    (hb : BoundedIncrements μ Z A) (hdrift : VarianceDrift μ Z B C)
    (hq : max (2 * s * C / B) (16 * B) ≤ q) :
    μ.real {ω | processSum Z ω < -q} ≤ 3 * Real.exp (-q / (16 * B)) := by
  -- Basic numeric consequences of `max (2sC/B) (16B) ≤ q`.
  have hq1 : 2 * (s : ℝ) * C / B ≤ q := le_trans (le_max_left _ _) hq
  have hq2 : 16 * B ≤ q := le_trans (le_max_right _ _) hq
  have hB16 : (0 : ℝ) < 16 * B := by positivity
  have hqpos : 0 < q := lt_of_lt_of_le hB16 hq2
  have hsCB_nonneg : 0 ≤ (s : ℝ) * C / B :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC.le) hB.le
  have hsCB_le : (s : ℝ) * C / B ≤ q / 2 := by
    have h2 : 2 * ((s : ℝ) * C / B) ≤ q := by
      have heq : 2 * ((s : ℝ) * C / B) = 2 * (s : ℝ) * C / B := by ring
      rw [heq]; exact hq1
    linarith
  -- `x = q / (16B) ≥ 1` is the exponent scale in the conclusion.
  set x : ℝ := q / (16 * B) with hx_def
  have hx1 : (1 : ℝ) ≤ x := by
    rw [hx_def, le_div_iff₀ hB16]
    linarith [hq2]
  have hxnn : 0 ≤ x := le_trans zero_le_one hx1
  -- Almost surely the cumulative conditional variance is nonnegative.
  have hvar_nonneg : ∀ᵐ ω ∂μ, 0 ≤ sumOfVariances μ Z ω := by
    have h1 : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ conditionalVariance μ Z i ω := by
      intro i
      exact condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    have h2 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ conditionalVariance μ Z i ω := ae_all_iff.2 h1
    filter_upwards [h2] with ω hω
    unfold sumOfVariances
    exact Finset.sum_nonneg fun i _ => hω i
  -- Almost surely the variance drift summed gives `sumVar ≤ B * sumMean + sC`.
  have hsum_le : ∀ᵐ ω ∂μ, sumOfVariances μ Z ω ≤ B * sumOfMeans μ Z ω + s * C := by
    filter_upwards [hdrift] with ω hω
    unfold sumOfVariances sumOfMeans
    calc (∑ i, conditionalVariance μ Z i ω)
        ≤ ∑ i, (B * conditionalMean μ Z i ω + C) :=
          Finset.sum_le_sum fun i _ => hω i
      _ = B * (∑ i, conditionalMean μ Z i ω) + s * C := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [Finset.sum_const, Finset.card_univ]
  -- Hence almost surely `sumOfMeans ≥ -(sC/B)`.
  have hlo : ∀ᵐ ω ∂μ, -((s : ℝ) * C / B) ≤ sumOfMeans μ Z ω := by
    filter_upwards [hvar_nonneg, hsum_le] with ω hv hs
    have h1 : -((s : ℝ) * C) ≤ B * sumOfMeans μ Z ω := by linarith
    have heq : -((s : ℝ) * C / B) = (-((s : ℝ) * C)) / B := by ring
    rw [heq, div_le_iff₀ hB]
    linarith [h1]
  -- Proposition 23 on the first interval `[-sC/B, q]`.
  have h0bound : μ.real {ω | processSum Z ω < -q ∧ -((s : ℝ) * C / B) ≤ sumOfMeans μ Z ω ∧
        sumOfMeans μ Z ω ≤ q} ≤ Real.exp (-x) := by
    have hr0 : -((s : ℝ) * C / B) < q := lt_of_le_of_lt (neg_nonpos.2 hsCB_nonneg) hqpos
    have hqlo0 : -(-((s : ℝ) * C / B)) < q := by
      rw [neg_neg]; linarith [hsCB_le, hqpos]
    have hqhi0 : q ≤ 2 * q - (-((s : ℝ) * C / B)) - 2 * (s : ℝ) * C / B := by
      have heq : 2 * q - (-((s : ℝ) * C / B)) - 2 * (s : ℝ) * C / B
          = 2 * q - (s : ℝ) * C / B := by ring
      rw [heq]; linarith [hsCB_le, hqpos]
    have h := proposition23 μ Z hA hB hC hAB hB₁ hb hdrift hr0 hqlo0 hqhi0
    refine le_trans h ?_
    have hsq : ((q : ℝ) / 2) ^ 2 ≤ (q - (s : ℝ) * C / B) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith [hqpos.le] : (0 : ℝ) ≤ q / 2)
      linarith [hsCB_le]
    have hfrac : ((q : ℝ) / 2) ^ 2 / (4 * B * q) ≤ (q - (s : ℝ) * C / B) ^ 2 / (4 * B * q) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hval : ((q : ℝ) / 2) ^ 2 / (4 * B * q) = x := by
      rw [hx_def]; field_simp; ring
    have heq2 : -((s : ℝ) * C / B) + q = q - (s : ℝ) * C / B := by ring
    apply Real.exp_le_exp.mpr
    have hle_exp : x ≤ (q - (s : ℝ) * C / B) ^ 2 / (4 * B * q) :=
      le_trans (le_of_eq hval.symm) hfrac
    have heq3 : -((-((s : ℝ) * C / B) + q) ^ 2) / (4 * B * q)
        = -((q - (s : ℝ) * C / B) ^ 2 / (4 * B * q)) := by
      rw [heq2]; exact neg_div (4 * B * q) ((q - (s : ℝ) * C / B) ^ 2)
    rw [heq3]
    exact neg_le_neg hle_exp
  -- Proposition 23 on the dyadic intervals `[2^j q, 2^(j+1) q]`, with the
  -- resulting exponential bound weakened to `exp (-x) * exp (-1)^j`.
  have hjbound : ∀ j : ℕ, μ.real {ω | processSum Z ω < -q ∧ (2 : ℝ) ^ j * q ≤ sumOfMeans μ Z ω ∧
        sumOfMeans μ Z ω ≤ (2 : ℝ) ^ (j + 1) * q} ≤ Real.exp (-x) * (Real.exp (-1)) ^ j := by
    intro j
    have ht : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) _
    have htq : 0 < (2 : ℝ) ^ j * q := mul_pos ht hqpos
    have hpow : ((2 : ℝ) ^ (j + 1)) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    have hrj : (2 : ℝ) ^ j * q < (2 : ℝ) ^ (j + 1) * q := by
      rw [hpow]; linarith [htq]
    have hqloj : -((2 : ℝ) ^ j * q) < q := by linarith [htq, hqpos]
    have hqhij : q ≤ 2 * ((2 : ℝ) ^ (j + 1) * q) - (2 : ℝ) ^ j * q - 2 * (s : ℝ) * C / B := by
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hqle : q ≤ (2 : ℝ) ^ j * q := by
        have := mul_le_mul_of_nonneg_right h1le hqpos.le
        simpa using this
      rw [hpow]
      nlinarith [hqle, hq1, htq]
    have h := proposition23 μ Z hA hB hC hAB hB₁ hb hdrift hrj hqloj hqhij
    refine le_trans h ?_
    -- The exponent `(2^j q + q)^2 / (4B 2^(j+1) q)` is at least `x + j`.
    have h2j : (j : ℝ) ≤ ((2 : ℝ) ^ (j + 1) - 1) * x := by
      have hlt : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
      have hcast : ((j + 1 : ℕ) : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hcast
      have hge : ((2 : ℝ) ^ (j + 1) - 1) * (1 : ℝ) ≤ ((2 : ℝ) ^ (j + 1) - 1) * x :=
        mul_le_mul_of_nonneg_left hx1 (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
          linarith)
      simp at hge
      linarith [hcast, hge]
    have hfrac : x + (j : ℝ) ≤ ((2 : ℝ) ^ j * q + q) ^ 2 / (4 * B * ((2 : ℝ) ^ (j + 1) * q)) := by
      have hsq : ((2 : ℝ) ^ j * q) ^ 2 ≤ ((2 : ℝ) ^ j * q + q) ^ 2 := by
        apply pow_le_pow_left₀ htq.le
        linarith [hqpos.le]
      have hdiv : ((2 : ℝ) ^ j * q) ^ 2 / (4 * B * ((2 : ℝ) ^ (j + 1) * q))
          ≤ ((2 : ℝ) ^ j * q + q) ^ 2 / (4 * B * ((2 : ℝ) ^ (j + 1) * q)) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      refine le_trans ?_ hdiv
      have hval : ((2 : ℝ) ^ j * q) ^ 2 / (4 * B * ((2 : ℝ) ^ (j + 1) * q))
          = (2 : ℝ) ^ (j + 1) * x := by
        rw [hpow, hx_def]; field_simp; ring
      rw [hval]
      have heq3 : ((2 : ℝ) ^ (j + 1) - 1) * x = (2 : ℝ) ^ (j + 1) * x - x := by ring
      linarith [h2j, heq3]
    have hexp : Real.exp (-(((2 : ℝ) ^ j * q + q) ^ 2) / (4 * B * ((2 : ℝ) ^ (j + 1) * q)))
        ≤ Real.exp (-(x + (j : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have heq4 : -(((2 : ℝ) ^ j * q + q) ^ 2) / (4 * B * ((2 : ℝ) ^ (j + 1) * q))
          = -(((2 : ℝ) ^ j * q + q) ^ 2 / (4 * B * ((2 : ℝ) ^ (j + 1) * q))) :=
        neg_div (4 * B * ((2 : ℝ) ^ (j + 1) * q)) (((2 : ℝ) ^ j * q + q) ^ 2)
      rw [heq4]
      exact neg_le_neg hfrac
    refine le_trans hexp ?_
    have h1 : (-(x + (j : ℝ))) = -x + (-(j : ℝ)) := by ring
    have h2 : Real.exp (-(j : ℝ)) = (Real.exp (-1)) ^ j := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1, Real.exp_add, h2]
  -- The dyadic cover: almost surely, `{Σ < -q}` is covered by the first
  -- interval and the dyadic intervals.
  have hcover : ({ω | processSum Z ω < -q} : Set Ω) ≤ᵐ[μ]
      Set.union ({ω | processSum Z ω < -q ∧ -((s : ℝ) * C / B) ≤ sumOfMeans μ Z ω ∧
          sumOfMeans μ Z ω ≤ q} : Set Ω)
        (⋃ j : ℕ, ({ω | processSum Z ω < -q ∧ (2 : ℝ) ^ j * q ≤ sumOfMeans μ Z ω ∧
          sumOfMeans μ Z ω ≤ (2 : ℝ) ^ (j + 1) * q} : Set Ω)) := by
    filter_upwards [hlo] with ω hω hmem
    have hproc : processSum Z ω < -q := hmem
    by_cases hle : sumOfMeans μ Z ω ≤ q
    · exact Set.mem_union_left _ ⟨hproc, hω, hle⟩
    · refine Set.mem_union_right _ ?_
      have hex : ∃ j : ℕ, sumOfMeans μ Z ω ≤ (2 : ℝ) ^ (j + 1) * q := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (sumOfMeans μ Z ω / q)
          (show (1 : ℝ) < 2 by norm_num)
        refine ⟨n, ?_⟩
        have h1 : sumOfMeans μ Z ω < (2 : ℝ) ^ n * q := by
          rwa [div_lt_iff₀ hqpos] at hn
        have h2 : (2 : ℝ) ^ n * q ≤ (2 : ℝ) ^ (n + 1) * q := by
          apply mul_le_mul_of_nonneg_right _ hqpos.le
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_pos (by norm_num) _).le (by norm_num)
        linarith [h1.le, h2]
      obtain ⟨j, hjle, hjmin⟩ : ∃ j : ℕ, sumOfMeans μ Z ω ≤ (2 : ℝ) ^ (j + 1) * q ∧
          ∀ k < j, ¬ sumOfMeans μ Z ω ≤ (2 : ℝ) ^ (k + 1) * q :=
        ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
      refine Set.mem_iUnion.mpr ⟨j, hproc, ?_, hjle⟩
      by_cases hj0 : j = 0
      · subst hj0
        simpa using (lt_of_not_ge hle).le
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        exact (lt_of_not_ge (hjmin j' (Nat.lt_succ_self j'))).le
  -- Assemble the measure estimate in `ℝ≥0∞`, then convert back to `ℝ`.
  have hlt1 : Real.exp (-1) < 1 := by
    have h := Real.exp_strictMono (show (-1 : ℝ) < 0 by norm_num)
    simpa using h
  have hsumm : Summable fun j : ℕ => Real.exp (-x) * (Real.exp (-1)) ^ j :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1).mul_left _
  have hE0μ : μ {ω | processSum Z ω < -q ∧ -((s : ℝ) * C / B) ≤ sumOfMeans μ Z ω ∧
        sumOfMeans μ Z ω ≤ q} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h0bound
  have hEjμ : ∀ j : ℕ, μ {ω | processSum Z ω < -q ∧ (2 : ℝ) ^ j * q ≤ sumOfMeans μ Z ω ∧
        sumOfMeans μ Z ω ≤ (2 : ℝ) ^ (j + 1) * q}
      ≤ ENNReal.ofReal (Real.exp (-x) * (Real.exp (-1)) ^ j) := by
    intro j
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hjbound j)
  have hμE : μ {ω | processSum Z ω < -q}
      ≤ ENNReal.ofReal (Real.exp (-x))
        + ENNReal.ofReal (∑' j : ℕ, Real.exp (-x) * (Real.exp (-1)) ^ j) := by
    refine le_trans (measure_mono_ae hcover) ?_
    refine le_trans (measure_union_le _ _) ?_
    refine add_le_add hE0μ ?_
    refine le_trans (measure_iUnion_le _) ?_
    refine le_trans (ENNReal.tsum_le_tsum hEjμ) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
  have hgeo : (∑' j : ℕ, Real.exp (-x) * (Real.exp (-1)) ^ j)
      = Real.exp (-x) * (1 - Real.exp (-1))⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt1]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h1e : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hexp1
  have hinv : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
    have hpos1 : (0 : ℝ) < 1 - Real.exp (-1) := by linarith [hlt1]
    rw [inv_le_iff_one_le_mul₀ hpos1]
    linarith [h1e]
  calc μ.real {ω | processSum Z ω < -q}
      ≤ (ENNReal.ofReal (Real.exp (-x))
          + ENNReal.ofReal (∑' j : ℕ, Real.exp (-x) * (Real.exp (-1)) ^ j)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hμE
    _ = Real.exp (-x) + ∑' j : ℕ, Real.exp (-x) * (Real.exp (-1)) ^ j := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (Real.exp_nonneg _),
          ENNReal.toReal_ofReal (tsum_nonneg fun j => by positivity)]
    _ = Real.exp (-x) + Real.exp (-x) * (1 - Real.exp (-1))⁻¹ := by rw [hgeo]
    _ ≤ 3 * Real.exp (-x) := by
        have hle2 : Real.exp (-x) * (1 - Real.exp (-1))⁻¹ ≤ Real.exp (-x) * 2 :=
          mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
        linarith [hle2, Real.exp_nonneg (-x)]
    _ = 3 * Real.exp (-q / (16 * B)) := by
        rw [hx_def, neg_div]
