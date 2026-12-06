-- Prove2me | Definitions.hex_3a.hex_a6.Def_RNotes_PartII_Chapter03_Entry_3_6_6_WatsonLimit
-- name    : RNotes_PartII_Chapter03_Entry_3_6_6_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:16:44.356173+00:00
-- url     : https://prove2.me/theorems/3aa623dd-6ef7-52f1-81f0-3589feec9f27
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_6_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_6_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_6_WatsonLimit of the rnote repository at 10f18208.

import Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson
import Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartII.Chapter03.Entry_3_6_6.Watson

open RNotes
open Filter Topology
open scoped BigOperators
/-! ## Passage from the terminating certificate to the Lambert series -/

noncomputable def lambertPositiveTerm (q : ℂ) (k : ℕ) : ℂ :=
  q ^ (2 * k ^ 2 + k) / (1 + (q ^ 2) ^ k)

noncomputable def lambertCutoffCoeff (q : ℂ) (N m : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
    RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff (q ^ 2) N m

noncomputable def lambertCutoffTerm (q : ℂ) (N m : ℕ) : ℂ :=
  lambertCutoffCoeff q N m * lambertPositiveTerm q (m + 1)

private theorem one_add_even_pow_inv_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(1 + (q ^ 2) ^ k)⁻¹‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hpow : Tendsto (fun k : ℕ => (q ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hden : Tendsto (fun k : ℕ => 1 + (q ^ 2) ^ k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hpow
  have hinv : Tendsto (fun k : ℕ => (1 + (q ^ 2) ^ k)⁻¹)
      atTop (𝓝 (1 : ℂ)) := by
    simpa using hden.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((1 + (q ^ 2) ^ 0)⁻¹)).trans (hC _ ⟨0, rfl⟩)
  exact ⟨C, hC0, fun k => hC _ ⟨k, rfl⟩⟩

private theorem lambertNumerator_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (2 * k ^ 2 + k) = thetaNatTerm (q ^ 3) (q ^ 4) k := by
  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem lambertPositiveTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (lambertPositiveTerm q) := by
  obtain ⟨C, hC0, hC⟩ := one_add_even_pow_inv_norm_bound q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hmajor : Summable
      (fun k : ℕ => C * ‖thetaNatTerm (q ^ 3) (q ^ 4) k‖) :=
    (summable_thetaNatTerm (q ^ 3) (q ^ 4) hq4).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro k
  rw [lambertPositiveTerm, div_eq_mul_inv, norm_mul,
    lambertNumerator_eq_thetaNatTerm]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hC k)
    (norm_nonneg (thetaNatTerm (q ^ 3) (q ^ 4) k))

theorem lambertCutoffCoeff_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => lambertCutoffCoeff q N m) atTop (𝓝 1) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hP := tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 2) hQ
  have hinf : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  have hcut :=
    RNotes.PartI.Chapter12.Entry_12_2_2.tendsto_cutoffCoeff
      (q ^ 2) hQ m
  unfold lambertCutoffCoeff
  convert hP.mul hcut using 1 <;> (try rfl)
  field_simp [hinf]

theorem exists_lambertCutoffCoeff_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N m : ℕ, ‖lambertCutoffCoeff q N m‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  obtain ⟨C₀, hC₀⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (q ^ 2) (q ^ 2) hQ
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    RNotes.PartI.Chapter12.Entry_12_2_2.exists_cutoffCoeff_norm_bound
      (q ^ 2) hQ
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)).trans (hC₀ 0)
  refine ⟨C₀ * C₁, mul_nonneg hC₀0 hC₁0, fun N m => ?_⟩
  rw [lambertCutoffCoeff, norm_mul]
  exact mul_le_mul (hC₀ N) (hC₁ N m) (norm_nonneg _) hC₀0

theorem lambertCutoffTerm_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => lambertCutoffTerm q N m) atTop
      (𝓝 (lambertPositiveTerm q (m + 1))) := by
  simpa [lambertCutoffTerm] using
    (lambertCutoffCoeff_tendsto q hq m).mul_const
      (lambertPositiveTerm q (m + 1))

theorem lambertCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' m : ℕ, lambertCutoffTerm q N m) atTop
      (𝓝 (∑' m : ℕ, lambertPositiveTerm q (m + 1))) := by
  obtain ⟨C, hC0, hC⟩ := exists_lambertCutoffCoeff_norm_bound q hq
  have htail : Summable (fun m : ℕ =>
      ‖lambertPositiveTerm q (m + 1)‖) :=
    (summable_nat_add_iff 1).2 (lambertPositiveTerm_summable q hq).norm
  have hbound : Summable (fun m : ℕ =>
      C * ‖lambertPositiveTerm q (m + 1)‖) := htail.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun m => lambertCutoffTerm_tendsto q hq m)
  exact Eventually.of_forall fun N m => by
    rw [lambertCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N m)
      (norm_nonneg (lambertPositiveTerm q (m + 1)))

theorem finiteLambertSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, finiteLambertTerm q N (k + 1)) =
      ∑' m : ℕ, lambertCutoffTerm q N m := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmN : m + 1 ≤ N :=
      Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    unfold finiteLambertTerm lambertCutoffTerm lambertCutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.eulerFinite lambertPositiveTerm
    rw [if_pos hmN]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m hm
    have hmN : ¬m + 1 ≤ N := by
      intro hle
      apply hm
      exact Finset.mem_range.mpr (by omega)
    simp [lambertCutoffTerm, lambertCutoffCoeff,
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff, hmN]

theorem finiteLambertSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        finiteLambertTerm q N (k + 1)) atTop
      (𝓝 (∑' m : ℕ, lambertPositiveTerm q (m + 1))) := by
  simpa only [finiteLambertSum_eq_cutoff_tsum] using
    lambertCutoffTerm_tsum_tendsto q hq

noncomputable def mockInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * Upstream.finiteQPoch q (q ^ 2) k * q ^ (k ^ 2) /
    Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k ^ 2

noncomputable def mockCutoffCoeff (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k))⁻¹
  else
    0

noncomputable def mockCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff q N k * mockInfiniteTerm q k

private theorem mockQuadratic_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (k ^ 2) = thetaNatTerm q (q ^ 2) k := by
  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  unfold thetaNatTerm
  rw [show (q ^ 2) ^ Nat.choose k 2 =
      q ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
  rw [← pow_add]
  congr 1
  omega

theorem mockInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (mockInfiniteTerm q) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hQ
  have hdenInf : qPochhammerInfinity (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-(q ^ 2)) (q ^ 2) (by simpa using hQ) hQ
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-(q ^ 2)) (q ^ 2) hQ hdenInf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) 0)⁻¹).trans
      (hC₂ 0)
  have hmajor : Summable
      (fun k : ℕ => (C₁ * C₂ ^ 2) *
        ‖thetaNatTerm q (q ^ 2) k‖) :=
    (summable_thetaNatTerm q (q ^ 2) hQ).norm.mul_left (C₁ * C₂ ^ 2)
  apply hmajor.of_norm_bounded
  intro k
  rw [mockInfiniteTerm, div_eq_mul_inv, ← inv_pow, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    mockQuadratic_eq_thetaNatTerm]
  calc
    ‖Upstream.finiteQPoch q (q ^ 2) k‖ *
          ‖thetaNatTerm q (q ^ 2) k‖ *
          ‖(Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k)⁻¹ ^ 2‖ =
        (‖Upstream.finiteQPoch q (q ^ 2) k‖ *
          ‖(Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k)⁻¹‖ ^ 2) *
            ‖thetaNatTerm q (q ^ 2) k‖ := by rw [norm_pow]; ring
    _ ≤ (C₁ * C₂ ^ 2) * ‖thetaNatTerm q (q ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₁ k) (by gcongr; exact hC₂ k)
          (sq_nonneg _) hC₁0) (norm_nonneg _)

theorem mockCutoffCoeff_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => mockCutoffCoeff q N k) atTop (𝓝 1) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hP := tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 2) hQ
  have hinf : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  have hsub := hP.comp (Filter.tendsto_sub_atTop_nat k)
  have hmain := hP.mul (hsub.inv₀ hinf)
  have hevent : ∀ᶠ N : ℕ in atTop,
      mockCutoffCoeff q N k =
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k))⁻¹ := by
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [mockCutoffCoeff, hN]
  have hlimit : qPochhammerInfinity (q ^ 2) (q ^ 2) *
      (qPochhammerInfinity (q ^ 2) (q ^ 2))⁻¹ = 1 :=
    mul_inv_cancel₀ hinf
  rw [← hlimit]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem exists_mockCutoffCoeff_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖mockCutoffCoeff q N k‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hP := tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 2) hQ
  have hinf : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  have hPinv := hP.inv₀ hinf
  obtain ⟨C₀, hC₀⟩ :=
    (Metric.isBounded_range_of_tendsto _ hP).exists_norm_le
  obtain ⟨C₁, hC₁⟩ :=
    (Metric.isBounded_range_of_tendsto _ hPinv).exists_norm_le
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)).trans
      (hC₀ _ ⟨0, rfl⟩)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₁ _ ⟨0, rfl⟩)
  refine ⟨C₀ * C₁, mul_nonneg hC₀0 hC₁0, fun N k => ?_⟩
  unfold mockCutoffCoeff
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (hC₀ _ ⟨N, rfl⟩) (hC₁ _ ⟨N - k, rfl⟩)
      (norm_nonneg _) hC₀0
  · rw [norm_zero]
    exact mul_nonneg hC₀0 hC₁0

theorem mockCutoffTerm_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => mockCutoffTerm q N k) atTop
      (𝓝 (mockInfiniteTerm q k)) := by
  simpa [mockCutoffTerm] using
    (mockCutoffCoeff_tendsto q hq k).mul_const (mockInfiniteTerm q k)

theorem mockCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, mockCutoffTerm q N k) atTop
      (𝓝 (∑' k : ℕ, mockInfiniteTerm q k)) := by
  obtain ⟨C, hC0, hC⟩ := exists_mockCutoffCoeff_norm_bound q hq
  have hbound : Summable
      (fun k : ℕ => C * ‖mockInfiniteTerm q k‖) :=
    (mockInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => mockCutoffTerm_tendsto q hq k)
  exact Eventually.of_forall fun N k => by
    rw [mockCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k)
      (norm_nonneg (mockInfiniteTerm q k))

theorem finiteMockSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteMockTerm q N k) =
      ∑' k : ℕ, mockCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold finiteMockTerm mockCutoffTerm mockCutoffCoeff mockInfiniteTerm
    rw [if_pos hkN]
    simp only [div_eq_mul_inv]
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [mockCutoffTerm, mockCutoffCoeff, hkN]

theorem finiteMockSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), finiteMockTerm q N k)
      atTop (𝓝 (∑' k : ℕ, mockInfiniteTerm q k)) := by
  simpa only [finiteMockSum_eq_cutoff_tsum] using
    mockCutoffTerm_tsum_tendsto q hq

theorem specializedPrefactor_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch q (q ^ 2) N) atTop
      (𝓝 (qPochhammerInfinity (q ^ 2) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2))) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hnum := tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 2) hQ
  have hden := tendsto_finiteQPoch_atTop q (q ^ 2) hQ
  have hden0 : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ
  exact hnum.div hden hden0

theorem watsonLimitIdentity
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 + 4 * (∑' m : ℕ, lambertPositiveTerm q (m + 1)) =
      (qPochhammerInfinity (q ^ 2) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2)) *
        (∑' k : ℕ, mockInfiniteTerm q k) := by
  have hleft : Tendsto
      (fun N : ℕ => 1 + 4 *
        (∑ k ∈ Finset.range N, finiteLambertTerm q N (k + 1))) atTop
      (𝓝 (1 + 4 * (∑' m : ℕ, lambertPositiveTerm q (m + 1)))) := by
    exact tendsto_const_nhds.add
      ((finiteLambertSum_tendsto q hq).const_mul 4)
  have hright : Tendsto
      (fun N : ℕ =>
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
          Upstream.finiteQPoch q (q ^ 2) N) *
          (∑ k ∈ Finset.range (N + 1), finiteMockTerm q N k)) atTop
      (𝓝 ((qPochhammerInfinity (q ^ 2) (q ^ 2) /
          qPochhammerInfinity q (q ^ 2)) *
        (∑' k : ℕ, mockInfiniteTerm q k))) :=
    (specializedPrefactor_tendsto q hq).mul (finiteMockSum_tendsto q hq)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N => (finiteWatsonEndpoint q hq0 hq N).symm

end RNotes.PartII.Chapter03.Entry_3_6_6.Watson


