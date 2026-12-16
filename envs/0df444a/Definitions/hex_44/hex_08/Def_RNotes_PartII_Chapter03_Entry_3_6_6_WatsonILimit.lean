-- Prove2me | Definitions.hex_44.hex_08.Def_RNotes_PartII_Chapter03_Entry_3_6_6_WatsonILimit
-- name    : RNotes_PartII_Chapter03_Entry_3_6_6_WatsonILimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:47:21.619324+00:00
-- url     : https://prove2.me/theorems/4408d517-4bee-512d-b82b-52ef2950cc41
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_6_WatsonILimit
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_6_WatsonILimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 40 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_6_WatsonILimit of the rnote repository at ff7e780a.

import Definitions.hex_ff.hex_a2.Def_RNotes_PartII_Chapter03_Entry_3_6_6_WatsonI
import Definitions.hex_3a.hex_a6.Def_RNotes_PartII_Chapter03_Entry_3_6_6_WatsonLimit

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RNotes.PartII.Chapter03.Entry_3_6_6.WatsonI

open RNotes
open Filter Topology
open scoped BigOperators

/-! ## The analytic limit of the `c=i` Watson certificate -/

noncomputable def pairFactor (r : ℂ) (k : ℕ) : ℂ :=
  (1 + (r ^ 2) ^ k) / (1 + (r ^ 2) ^ (2 * k))

noncomputable def pairedPositiveTerm (r : ℂ) (k : ℕ) : ℂ :=
  r ^ (2 * k ^ 2 + k) * pairFactor r k

noncomputable def pairedCutoffTerm (r : ℂ) (N m : ℕ) : ℂ :=
  Watson.lambertCutoffCoeff r N m * pairedPositiveTerm r (m + 1)

private theorem pairFactor_tendsto
    (r : ℂ) (hr : ‖r‖ < 1) :
    Tendsto (pairFactor r) atTop (𝓝 1) := by
  have hQ : ‖r ^ 2‖ < 1 := norm_sq_lt_one r hr
  have hpow : Tendsto (fun k : ℕ => (r ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hQ2 : ‖(r ^ 2) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg (r ^ 2)) hQ (by norm_num)
  have hpowTwo : Tendsto (fun k : ℕ => (r ^ 2) ^ (2 * k)) atTop (𝓝 0) := by
    convert tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ2 using 1 <;> (try rfl)
    · funext k
      rw [pow_mul]
  have hnum : Tendsto (fun k : ℕ => 1 + (r ^ 2) ^ k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hpow
  have hden : Tendsto (fun k : ℕ => 1 + (r ^ 2) ^ (2 * k)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hpowTwo
  first | exact hnum.div hden (by norm_num : (1 : ℂ) ≠ 0) | (have hsimpa_aux := hnum.div hden (by norm_num : (1 : ℂ) ≠ 0); simp [pairFactor] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden (by norm_num : (1 : ℂ) ≠ 0); simp [pairFactor] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta pairFactor; simpa [pairFactor] using hnum.div hden (by norm_num : (1 : ℂ) ≠ 0)) | simpa [pairFactor] using hnum.div hden (by norm_num : (1 : ℂ) ≠ 0)

private theorem exists_pairFactor_norm_bound
    (r : ℂ) (hr : ‖r‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖pairFactor r k‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ (pairFactor_tendsto r hr)).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg (pairFactor r 0)).trans (hC _ ⟨0, rfl⟩)
  exact ⟨C, hC0, fun k => hC _ ⟨k, rfl⟩⟩

private theorem pairedNumerator_eq_thetaNatTerm (r : ℂ) (k : ℕ) :
    r ^ (2 * k ^ 2 + k) = thetaNatTerm (r ^ 3) (r ^ 4) k := by
  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem pairedPositiveTerm_summable
    (r : ℂ) (hr : ‖r‖ < 1) :
    Summable (pairedPositiveTerm r) := by
  obtain ⟨C, hC0, hC⟩ := exists_pairFactor_norm_bound r hr
  have hr4 : ‖r ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hmajor : Summable
      (fun k : ℕ => C * ‖thetaNatTerm (r ^ 3) (r ^ 4) k‖) :=
    (summable_thetaNatTerm (r ^ 3) (r ^ 4) hr4).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro k
  rw [pairedPositiveTerm, norm_mul, pairedNumerator_eq_thetaNatTerm]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hC k)
    (norm_nonneg (thetaNatTerm (r ^ 3) (r ^ 4) k))

theorem pairedCutoffTerm_tendsto
    (r : ℂ) (hr : ‖r‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => pairedCutoffTerm r N m) atTop
      (𝓝 (pairedPositiveTerm r (m + 1))) := by
  simpa [pairedCutoffTerm] using
    (Watson.lambertCutoffCoeff_tendsto r hr m).mul_const
      (pairedPositiveTerm r (m + 1))

theorem pairedCutoffTerm_tsum_tendsto
    (r : ℂ) (hr : ‖r‖ < 1) :
    Tendsto (fun N : ℕ => ∑' m : ℕ, pairedCutoffTerm r N m) atTop
      (𝓝 (∑' m : ℕ, pairedPositiveTerm r (m + 1))) := by
  obtain ⟨C, hC0, hC⟩ := Watson.exists_lambertCutoffCoeff_norm_bound r hr
  have htail : Summable (fun m : ℕ => ‖pairedPositiveTerm r (m + 1)‖) :=
    (summable_nat_add_iff 1).2 (pairedPositiveTerm_summable r hr).norm
  have hbound : Summable
      (fun m : ℕ => C * ‖pairedPositiveTerm r (m + 1)‖) :=
    htail.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun m => pairedCutoffTerm_tendsto r hr m)
  exact Eventually.of_forall fun N m => by
    rw [pairedCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N m)
      (norm_nonneg (pairedPositiveTerm r (m + 1)))

theorem finiteBilateralPairSum_eq_cutoff_tsum (r : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, finiteBilateralPairTerm r N (k + 1)) =
      ∑' m : ℕ, pairedCutoffTerm r N m := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmN : m + 1 ≤ N :=
      Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    unfold finiteBilateralPairTerm pairedCutoffTerm
      Watson.lambertCutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.eulerFinite
      pairedPositiveTerm pairFactor
    rw [if_pos hmN]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m hm
    have hmN : ¬m + 1 ≤ N := by
      intro hle
      apply hm
      exact Finset.mem_range.mpr (by omega)
    simp [pairedCutoffTerm, Watson.lambertCutoffCoeff,
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff, hmN]

theorem finiteBilateralPairSum_tendsto
    (r : ℂ) (hr : ‖r‖ < 1) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        finiteBilateralPairTerm r N (k + 1)) atTop
      (𝓝 (∑' m : ℕ, pairedPositiveTerm r (m + 1))) := by
  simpa only [finiteBilateralPairSum_eq_cutoff_tsum] using
    pairedCutoffTerm_tsum_tendsto r hr

noncomputable def unilateralInfiniteTerm (r : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * Upstream.finiteQPoch r (r ^ 2) k * r ^ (k ^ 2) /
    Upstream.finiteQPoch (-r ^ 4) (r ^ 4) k

noncomputable def unilateralCutoffTerm (r : ℂ) (N k : ℕ) : ℂ :=
  Watson.mockCutoffCoeff r N k * unilateralInfiniteTerm r k

private theorem unilateralQuadratic_eq_thetaNatTerm (r : ℂ) (k : ℕ) :
    r ^ (k ^ 2) = thetaNatTerm r (r ^ 2) k := by
  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  unfold thetaNatTerm
  rw [show (r ^ 2) ^ Nat.choose k 2 =
      r ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
  rw [← pow_add]
  congr 1
  omega

theorem unilateralInfiniteTerm_summable
    (r : ℂ) (hr : ‖r‖ < 1) :
    Summable (unilateralInfiniteTerm r) := by
  have hQ : ‖r ^ 2‖ < 1 := norm_sq_lt_one r hr
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound r (r ^ 2) hQ
  have hr4 : ‖r ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hdenInf : qPochhammerInfinity (-r ^ 4) (r ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-r ^ 4) (r ^ 4) (by simpa using hr4) hr4
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-r ^ 4) (r ^ 4) hr4 hdenInf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch r (r ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (-r ^ 4) (r ^ 4) 0)⁻¹).trans
      (hC₂ 0)
  have hmajor : Summable
      (fun k : ℕ => (C₁ * C₂) * ‖thetaNatTerm r (r ^ 2) k‖) :=
    (summable_thetaNatTerm r (r ^ 2) hQ).norm.mul_left (C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro k
  rw [unilateralInfiniteTerm, div_eq_mul_inv, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    unilateralQuadratic_eq_thetaNatTerm]
  calc
    ‖Upstream.finiteQPoch r (r ^ 2) k‖ *
          ‖thetaNatTerm r (r ^ 2) k‖ *
          ‖(Upstream.finiteQPoch (-r ^ 4) (r ^ 4) k)⁻¹‖ =
        (‖Upstream.finiteQPoch r (r ^ 2) k‖ *
          ‖(Upstream.finiteQPoch (-r ^ 4) (r ^ 4) k)⁻¹‖) *
            ‖thetaNatTerm r (r ^ 2) k‖ := by ring
    _ ≤ (C₁ * C₂) * ‖thetaNatTerm r (r ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₁ k) (hC₂ k) (norm_nonneg _) hC₁0)
        (norm_nonneg _)

theorem unilateralCutoffTerm_tendsto
    (r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => unilateralCutoffTerm r N k) atTop
      (𝓝 (unilateralInfiniteTerm r k)) := by
  simpa [unilateralCutoffTerm] using
    (Watson.mockCutoffCoeff_tendsto r hr k).mul_const
      (unilateralInfiniteTerm r k)

theorem unilateralCutoffTerm_tsum_tendsto
    (r : ℂ) (hr : ‖r‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, unilateralCutoffTerm r N k) atTop
      (𝓝 (∑' k : ℕ, unilateralInfiniteTerm r k)) := by
  obtain ⟨C, hC0, hC⟩ := Watson.exists_mockCutoffCoeff_norm_bound r hr
  have hbound : Summable
      (fun k : ℕ => C * ‖unilateralInfiniteTerm r k‖) :=
    (unilateralInfiniteTerm_summable r hr).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => unilateralCutoffTerm_tendsto r hr k)
  exact Eventually.of_forall fun N k => by
    rw [unilateralCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k)
      (norm_nonneg (unilateralInfiniteTerm r k))

theorem finiteUnilateralSum_eq_cutoff_tsum (r : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteUnilateralTerm r N k) =
      ∑' k : ℕ, unilateralCutoffTerm r N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold finiteUnilateralTerm unilateralCutoffTerm
      Watson.mockCutoffCoeff unilateralInfiniteTerm
    rw [if_pos hkN]
    simp only [div_eq_mul_inv]
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [unilateralCutoffTerm, Watson.mockCutoffCoeff, hkN]

theorem finiteUnilateralSum_tendsto
    (r : ℂ) (hr : ‖r‖ < 1) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
        finiteUnilateralTerm r N k) atTop
      (𝓝 (∑' k : ℕ, unilateralInfiniteTerm r k)) := by
  simpa only [finiteUnilateralSum_eq_cutoff_tsum] using
    unilateralCutoffTerm_tsum_tendsto r hr

theorem watsonILimitIdentity
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    1 + 2 * (∑' m : ℕ, pairedPositiveTerm r (m + 1)) =
      (qPochhammerInfinity (r ^ 2) (r ^ 2) /
        qPochhammerInfinity r (r ^ 2)) *
        (∑' k : ℕ, unilateralInfiniteTerm r k) := by
  have hleft : Tendsto
      (fun N : ℕ => 1 + 2 *
        (∑ k ∈ Finset.range N, finiteBilateralPairTerm r N (k + 1))) atTop
      (𝓝 (1 + 2 * (∑' m : ℕ, pairedPositiveTerm r (m + 1)))) := by
    exact tendsto_const_nhds.add
      ((finiteBilateralPairSum_tendsto r hr).const_mul 2)
  have hright : Tendsto
      (fun N : ℕ =>
        (Upstream.finiteQPoch (r ^ 2) (r ^ 2) N /
          Upstream.finiteQPoch r (r ^ 2) N) *
          (∑ k ∈ Finset.range (N + 1), finiteUnilateralTerm r N k)) atTop
      (𝓝 ((qPochhammerInfinity (r ^ 2) (r ^ 2) /
          qPochhammerInfinity r (r ^ 2)) *
        (∑' k : ℕ, unilateralInfiniteTerm r k))) :=
    (Watson.specializedPrefactor_tendsto r hr).mul
      (finiteUnilateralSum_tendsto r hr)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N => (finiteWatsonEndpoint r hr0 hr N).symm

noncomputable def iPositiveTerm (r : ℂ) (k : ℕ) : ℂ :=
  r ^ (2 * k ^ 2 + k) / (1 + Complex.I * (r ^ 2) ^ k)

noncomputable def iReflectedTerm (r : ℂ) (k : ℕ) : ℂ :=
  r ^ (2 * k ^ 2 + k) / ((r ^ 2) ^ k + Complex.I)

noncomputable def iBilateralTerm (r : ℂ) (n : ℤ) : ℂ :=
  r ^ (2 * n ^ 2 + n) / (1 + Complex.I * r ^ (2 * n))

noncomputable def iBilateralSeries (r : ℂ) : ℂ :=
  ∑' n : ℤ, iBilateralTerm r n

private theorem exists_iPositiveDenInv_norm_bound
    (r : ℂ) (hr : ‖r‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ‖(1 + Complex.I * (r ^ 2) ^ k)⁻¹‖ ≤ C := by
  have hQ : ‖r ^ 2‖ < 1 := norm_sq_lt_one r hr
  have hpow : Tendsto (fun k : ℕ => (r ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hden : Tendsto (fun k : ℕ => 1 + Complex.I * (r ^ 2) ^ k)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  have hinv : Tendsto (fun k : ℕ => (1 + Complex.I * (r ^ 2) ^ k)⁻¹)
      atTop (𝓝 (1 : ℂ)) := by
    simpa using hden.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((1 + Complex.I * (r ^ 2) ^ 0)⁻¹)).trans
      (hC _ ⟨0, rfl⟩)
  exact ⟨C, hC0, fun k => hC _ ⟨k, rfl⟩⟩

private theorem exists_iReflectedDenInv_norm_bound
    (r : ℂ) (hr : ‖r‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ‖((r ^ 2) ^ k + Complex.I)⁻¹‖ ≤ C := by
  have hQ : ‖r ^ 2‖ < 1 := norm_sq_lt_one r hr
  have hpow : Tendsto (fun k : ℕ => (r ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hden : Tendsto (fun k : ℕ => (r ^ 2) ^ k + Complex.I)
      atTop (𝓝 Complex.I) := by
    simpa using hpow.add_const Complex.I
  have hinv : Tendsto (fun k : ℕ => ((r ^ 2) ^ k + Complex.I)⁻¹)
      atTop (𝓝 (Complex.I)⁻¹) := hden.inv₀ Complex.I_ne_zero
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg (((r ^ 2) ^ 0 + Complex.I)⁻¹)).trans
      (hC _ ⟨0, rfl⟩)
  exact ⟨C, hC0, fun k => hC _ ⟨k, rfl⟩⟩

theorem iPositiveTerm_summable
    (r : ℂ) (hr : ‖r‖ < 1) : Summable (iPositiveTerm r) := by
  obtain ⟨C, hC0, hC⟩ := exists_iPositiveDenInv_norm_bound r hr
  have hr4 : ‖r ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hmajor : Summable
      (fun k : ℕ => C * ‖thetaNatTerm (r ^ 3) (r ^ 4) k‖) :=
    (summable_thetaNatTerm (r ^ 3) (r ^ 4) hr4).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro k
  rw [iPositiveTerm, div_eq_mul_inv, norm_mul,
    pairedNumerator_eq_thetaNatTerm]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hC k)
    (norm_nonneg (thetaNatTerm (r ^ 3) (r ^ 4) k))

theorem iReflectedTerm_summable
    (r : ℂ) (hr : ‖r‖ < 1) : Summable (iReflectedTerm r) := by
  obtain ⟨C, hC0, hC⟩ := exists_iReflectedDenInv_norm_bound r hr
  have hr4 : ‖r ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hmajor : Summable
      (fun k : ℕ => C * ‖thetaNatTerm (r ^ 3) (r ^ 4) k‖) :=
    (summable_thetaNatTerm (r ^ 3) (r ^ 4) hr4).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro k
  rw [iReflectedTerm, div_eq_mul_inv, norm_mul,
    pairedNumerator_eq_thetaNatTerm]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hC k)
    (norm_nonneg (thetaNatTerm (r ^ 3) (r ^ 4) k))

theorem iBilateralTerm_natCast (r : ℂ) (k : ℕ) :
    iBilateralTerm r (k : ℤ) = iPositiveTerm r k := by
  unfold iBilateralTerm iPositiveTerm
  have hnum : 2 * (k : ℤ) ^ 2 + (k : ℤ) =
      ((2 * k ^ 2 + k : ℕ) : ℤ) := by norm_num
  have hden : 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) := by norm_num
  rw [hnum, hden, zpow_natCast, zpow_natCast]
  congr 3
  rw [← pow_mul]

theorem iBilateralTerm_neg_natCast
    (r : ℂ) (hr0 : r ≠ 0) (k : ℕ) :
    iBilateralTerm r (-(k : ℤ)) = iReflectedTerm r k := by
  unfold iBilateralTerm iReflectedTerm
  rw [show (r ^ 2) ^ k = r ^ (2 * k) by rw [← pow_mul]]
  rw [show 2 * (-(k : ℤ)) ^ 2 + (-(k : ℤ)) =
      2 * (k : ℤ) ^ 2 - k by ring,
    show 2 * (-(k : ℤ)) = -(2 * (k : ℤ)) by ring,
    ← zpow_natCast r (2 * k ^ 2 + k),
    ← zpow_natCast r (2 * k), zpow_neg]
  have hrpow : r ^ (2 * (k : ℤ)) ≠ 0 := zpow_ne_zero _ hr0
  field_simp [hrpow, Complex.I_ne_zero]
  rw [← zpow_add₀ hr0]
  congr 1
  norm_num
  ring

theorem pairDenominator_ne_zero
    (r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    1 + (r ^ 2) ^ (2 * k) ≠ 0 := by
  by_cases hk : k = 0
  · subst k
    norm_num
  · intro hzero
    have hpow : (r ^ 2) ^ (2 * k) = -1 :=
      eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm hpow
    rw [norm_pow, norm_neg, norm_one] at hnorm
    have hQ : ‖r ^ 2‖ < 1 := norm_sq_lt_one r hr
    have hlt := pow_lt_one₀ (norm_nonneg (r ^ 2)) hQ
      (show 2 * k ≠ 0 by omega)
    linarith

theorem iBilateralTerm_summable
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    Summable (iBilateralTerm r) := by
  have hpositive := iPositiveTerm_summable r hr
  have hreflected : Summable (fun k : ℕ => iReflectedTerm r (k + 1)) :=
    (summable_nat_add_iff 1).2 (iReflectedTerm_summable r hr)
  have hrec : Summable (Int.rec (motive := fun _ => ℂ)
      (iPositiveTerm r) (fun k => iReflectedTerm r (k + 1))) :=
    hpositive.int_rec hreflected
  apply hrec.congr
  intro z
  cases z with
  | ofNat k => exact (iBilateralTerm_natCast r k).symm
  | negSucc k =>
      first | exact (iBilateralTerm_neg_natCast r hr0 (k + 1)).symm
            | (have hsimpa_aux := (iBilateralTerm_neg_natCast r hr0 (k + 1)).symm; simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (iBilateralTerm_neg_natCast r hr0 (k + 1)).symm; simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using (iBilateralTerm_neg_natCast r hr0 (k + 1)).symm)
            | simpa only [Int.negSucc_eq] using (iBilateralTerm_neg_natCast r hr0 (k + 1)).symm

theorem iPair_identity (r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    (1 + Complex.I) * (iPositiveTerm r k + iReflectedTerm r k) =
      2 * pairedPositiveTerm r k := by
  unfold iPositiveTerm iReflectedTerm pairedPositiveTerm pairFactor
  have hpair := pairDenominator_ne_zero r hr k
  have hprodEq :
      (1 + Complex.I * (r ^ 2) ^ k) *
          ((r ^ 2) ^ k + Complex.I) =
        Complex.I * (1 + (r ^ 2) ^ (2 * k)) := by
    rw [show (r ^ 2) ^ (2 * k) = ((r ^ 2) ^ k) ^ 2 by
      rw [show 2 * k = k * 2 by omega, pow_mul]]
    linear_combination ((r ^ 2) ^ k) * Complex.I_sq
  have hprod :
      (1 + Complex.I * (r ^ 2) ^ k) *
          ((r ^ 2) ^ k + Complex.I) ≠ 0 := by
    rw [hprodEq]
    exact mul_ne_zero Complex.I_ne_zero hpair
  have hleft : 1 + Complex.I * (r ^ 2) ^ k ≠ 0 :=
    left_ne_zero_of_mul hprod
  have hright : (r ^ 2) ^ k + Complex.I ≠ 0 :=
    right_ne_zero_of_mul hprod
  have hscalar :
      (1 + Complex.I) *
          ((1 + Complex.I * (r ^ 2) ^ k)⁻¹ +
            ((r ^ 2) ^ k + Complex.I)⁻¹) =
        2 * (1 + (r ^ 2) ^ k) /
          (1 + (r ^ 2) ^ (2 * k)) := by
    field_simp [hleft, hright, hpair]
    rw [hprodEq]
    linear_combination
      (1 + (r ^ 2) ^ k + ((r ^ 2) ^ k) ^ 2 + ((r ^ 2) ^ k) ^ 3) *
        Complex.I_sq
  calc
    (1 + Complex.I) *
        (r ^ (2 * k ^ 2 + k) / (1 + Complex.I * (r ^ 2) ^ k) +
          r ^ (2 * k ^ 2 + k) / ((r ^ 2) ^ k + Complex.I)) =
        r ^ (2 * k ^ 2 + k) *
          ((1 + Complex.I) *
            ((1 + Complex.I * (r ^ 2) ^ k)⁻¹ +
              ((r ^ 2) ^ k + Complex.I)⁻¹)) := by
      simp only [div_eq_mul_inv]
      ring
    _ = r ^ (2 * k ^ 2 + k) *
        (2 * (1 + (r ^ 2) ^ k) /
          (1 + (r ^ 2) ^ (2 * k))) := by rw [hscalar]
    _ = 2 *
        (r ^ (2 * k ^ 2 + k) *
          ((1 + (r ^ 2) ^ k) / (1 + (r ^ 2) ^ (2 * k)))) := by ring

theorem iBilateralSeries_eq_pairedPositive
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    (1 + Complex.I) * iBilateralSeries r =
      1 + 2 * (∑' m : ℕ, pairedPositiveTerm r (m + 1)) := by
  have hpositive := iPositiveTerm_summable r hr
  have hreflectedAll := iReflectedTerm_summable r hr
  have hreflected : Summable (fun k : ℕ => iReflectedTerm r (k + 1)) :=
    (summable_nat_add_iff 1).2 hreflectedAll
  have hterms : iBilateralTerm r =
      Int.rec (motive := fun _ => ℂ) (iPositiveTerm r)
        (fun k => iReflectedTerm r (k + 1)) := by
    funext z
    cases z with
    | ofNat k => exact iBilateralTerm_natCast r k
    | negSucc k =>
        first | exact iBilateralTerm_neg_natCast r hr0 (k + 1)
              | (have hsimpa_aux := iBilateralTerm_neg_natCast r hr0 (k + 1); simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := iBilateralTerm_neg_natCast r hr0 (k + 1); simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using iBilateralTerm_neg_natCast r hr0 (k + 1))
              | simpa only [Int.negSucc_eq] using iBilateralTerm_neg_natCast r hr0 (k + 1)
  have hpairSummable : Summable (fun m : ℕ =>
      iPositiveTerm r (m + 1) + iReflectedTerm r (m + 1)) :=
    ((summable_nat_add_iff 1).2 hpositive).add hreflected
  have hpairs :
      (1 + Complex.I) *
          (∑' m : ℕ, (iPositiveTerm r (m + 1) +
            iReflectedTerm r (m + 1))) =
        2 * (∑' m : ℕ, pairedPositiveTerm r (m + 1)) := by
    calc
      (1 + Complex.I) *
          (∑' m : ℕ, (iPositiveTerm r (m + 1) +
            iReflectedTerm r (m + 1))) =
          ∑' m : ℕ, (1 + Complex.I) *
            (iPositiveTerm r (m + 1) + iReflectedTerm r (m + 1)) := by
              rw [tsum_mul_left]
      _ = ∑' m : ℕ, 2 * pairedPositiveTerm r (m + 1) := by
        apply tsum_congr
        intro m
        exact iPair_identity r hr (m + 1)
      _ = 2 * (∑' m : ℕ, pairedPositiveTerm r (m + 1)) :=
        tsum_mul_left
  unfold iBilateralSeries
  rw [hterms, tsum_int_rec hpositive hreflected,
    hpositive.tsum_eq_zero_add]
  have hzero : iPositiveTerm r 0 = (1 - Complex.I) / 2 := by
    norm_num [iPositiveTerm]
    have hne : 1 + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      norm_num at this
    field_simp [hne]
    linear_combination Complex.I_sq
  rw [hzero]
  rw [add_assoc]
  rw [← ((summable_nat_add_iff 1).2 hpositive).tsum_add hreflected]
  rw [mul_add, hpairs]
  have hunit : (1 + Complex.I) * ((1 - Complex.I) / 2) = 1 := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [hunit]

theorem entry_12_2_1_i
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    (qPochhammerInfinity r (r ^ 2) /
        qPochhammerInfinity (r ^ 2) (r ^ 2)) *
        ((1 + Complex.I) * iBilateralSeries r) =
      ∑' k : ℕ, unilateralInfiniteTerm r k := by
  have hE : qPochhammerInfinity (r ^ 2) (r ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (r ^ 2) (norm_sq_lt_one r hr)
  have hP : qPochhammerInfinity r (r ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      r (r ^ 2) hr (norm_sq_lt_one r hr)
  have hlimit := watsonILimitIdentity r hr0 hr
  rw [← iBilateralSeries_eq_pairedPositive r hr0 hr] at hlimit
  field_simp [hE, hP] at hlimit ⊢
  exact hlimit

noncomputable def negSpecializedUnilateralTerm (q : ℂ) (k : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) k * q ^ (k ^ 2) /
    Upstream.finiteQPoch (-q ^ 4) (q ^ 4) k

noncomputable def negSpecializedUnilateralSeries (q : ℂ) : ℂ :=
  ∑' k : ℕ, negSpecializedUnilateralTerm q k

theorem unilateralInfiniteTerm_neg_eq_leftTerm (q : ℂ) (k : ℕ) :
    unilateralInfiniteTerm (-q) k =
      negSpecializedUnilateralTerm q k := by
  have heven : Even (k + k ^ 2) := by
    convert Nat.even_mul_succ_self k using 1 <;> (try rfl) <;> ring
  have hsign :
      (-1 : ℂ) ^ k * (-q) ^ (k ^ 2) = q ^ (k ^ 2) := by
    rw [show -q = (-1 : ℂ) * q by ring, mul_pow, ← mul_assoc,
      ← pow_add, heven.neg_one_pow, one_mul]
  unfold unilateralInfiniteTerm
    negSpecializedUnilateralTerm
  rw [show (-q) ^ 2 = q ^ 2 by ring,
    show (-q) ^ 4 = q ^ 4 by ring]
  rw [show (-1 : ℂ) ^ k * Upstream.finiteQPoch (-q) (q ^ 2) k *
      (-q) ^ (k ^ 2) =
        Upstream.finiteQPoch (-q) (q ^ 2) k *
          ((-1 : ℂ) ^ k * (-q) ^ (k ^ 2)) by ring,
    hsign]

theorem unilateralInfiniteSeries_neg_eq_leftSeries (q : ℂ) :
    (∑' k : ℕ, unilateralInfiniteTerm (-q) k) =
      negSpecializedUnilateralSeries q := by
  unfold negSpecializedUnilateralSeries
  apply tsum_congr
  exact unilateralInfiniteTerm_neg_eq_leftTerm q

theorem entry_12_2_1_neg_q_i
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity (q ^ 2) (q ^ 2)) *
        ((1 + Complex.I) * iBilateralSeries (-q)) =
      negSpecializedUnilateralSeries q := by
  have h := entry_12_2_1_i (-q) (neg_ne_zero.mpr hq0) (by simpa) 
  rw [show (-q) ^ 2 = q ^ 2 by ring,
    unilateralInfiniteSeries_neg_eq_leftSeries] at h
  exact h

end RNotes.PartII.Chapter03.Entry_3_6_6.WatsonI


