-- Prove2me | Definitions.hex_da.hex_76.Def_RNotes_PartII_Chapter04_Entry_4_2_14_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_14_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:15:04.157193+00:00
-- url     : https://prove2.me/theorems/da76947d-5e7b-5d98-b526-ed689d752348
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_14_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_14_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_14_WatsonLimit of the rnote repository at ff7e780a.

import Definitions.hex_80.hex_c4.Def_RNotes_PartII_Chapter04_Entry_4_2_14_Watson
import Definitions.hex_4a.hex_65.Def_RNotes_PartII_Chapter04_Entry_4_2_11_WatsonLimit

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.14: Watson endpoint and terminating limit

The left endpoint is Entry 4.2.11's finite theta kernel with the additional
factor `(-1)^k`.  On the transformed side, replacing the fixed parameter
`-q^2` by `q^2` replaces the product denominator `(q^4;q^4)_k` by
`(q^2;q^2)_k^2`.  The cutoff coefficients and finite prefactor are unchanged,
so their convergence can be reused directly.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_14.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-! ## Endpoint algebra -/

/-- The transformed coefficient after the two reciprocal parameters reach
their common zero-scale endpoint. -/
noncomputable def endpointFourTerm (q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch q Q k /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch Q Q k) *
    q ^ ((2 * N + 3) * k)

/-- The unilateral summand printed on the right of Entry 4.2.14. -/
noncomputable def sourceInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * Upstream.finiteQPoch q (q ^ 2) k *
      q ^ (k * (k + 2)) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) k) ^ 2

/-- The printed summand multiplied by the terminating Euler cutoff. -/
noncomputable def finiteSourceTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k)) *
    sourceInfiniteTerm q k

/-- Evaluating the reciprocal deformations gives the transformed endpoint
coefficient before the terminating parameter is cleared. -/
theorem extendedFourTerm_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourTerm q 0 N k = endpointFourTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hQPoch : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hC : q * Q⁻¹ ^ (N + 1) ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero _ (inv_ne_zero hQ0))
  have htri : Q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hQ0
  have hpower :
      (-1 : ℂ) ^ k * Q ^ k =
        (-(q * Q⁻¹ ^ (N + 1))) ^ k * q ^ ((2 * N + 3) * k) := by
    have hcancel : (Q⁻¹ ^ (N + 1)) ^ k * Q ^ ((N + 1) * k) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hQ0, one_pow]
    rw [show -(q * Q⁻¹ ^ (N + 1)) =
        (-1 : ℂ) * (q * Q⁻¹ ^ (N + 1)) by ring,
      mul_pow, mul_pow]
    rw [show q ^ ((2 * N + 3) * k) =
        q ^ k * Q ^ ((N + 1) * k) by
      dsimp [Q]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring]
    calc
      (-1 : ℂ) ^ k * Q ^ k =
          (-1 : ℂ) ^ k * Q ^ k *
            ((Q⁻¹ ^ (N + 1)) ^ k * Q ^ ((N + 1) * k)) := by
        rw [hcancel, mul_one]
      _ = (-1 : ℂ) ^ k * (q ^ k * (Q⁻¹ ^ (N + 1)) ^ k) *
          (q ^ k * Q ^ ((N + 1) * k)) := by
        dsimp [Q]
        ring
  have hratio :
      (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
          ((-(q * Q⁻¹ ^ (N + 1))) ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
        q ^ ((2 * N + 3) * k) := by
    have hden : (-(q * Q⁻¹ ^ (N + 1))) ^ k ≠ 0 :=
      pow_ne_zero k (neg_ne_zero.mpr hC)
    calc
      _ = ((-1 : ℂ) ^ k * Q ^ k) /
          (-(q * Q⁻¹ ^ (N + 1))) ^ k := by
        field_simp [htri, hden]
      _ = _ := (div_eq_iff hden).2 (by
        simpa [mul_comm] using hpower)
  unfold extendedFourTerm endpointFourTerm
  dsimp only [Q]
  rw [scaledInverseParameterDeformation_at_zero,
    scaledInverseParameterDeformation_at_zero]
  simp only [mul_zero]
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k = 1 := by
    simp [Upstream.finiteQPoch]
  rw [show Upstream.finiteQPoch (0 : ℂ) (q ^ 2) k = 1 by
    simpa only [Q] using hzero]
  simp only [mul_one]
  dsimp only [Q] at hhammer hQPoch hratio ⊢
  have hT :
      (-(q * (q ^ 2)⁻¹ ^ (N + 1))) ^ k *
          (q ^ 2) ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (by simpa [Q] using hC)))
      (by simpa [Q] using htri)
  have hclear := hratio
  field_simp [hT] at hclear
  have hclear' := congrArg (fun z : ℂ => z *
    (Upstream.finiteQPoch q (q ^ 2) k *
      Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ N) (q ^ 2) k)) hclear
  field_simp [hhammer, hQPoch, hT]
  convert hclear' using 1 <;> (try rfl) <;> ring

/-- Clearing the terminating parameter leaves the printed summand multiplied
by the standard initial Euler cutoff. -/
theorem endpointFourTerm_eq_finiteSourceTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm q N k = finiteSourceTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hPNk : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hPk : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have hterm := terminatingParameter_cleared Q hQ0 N k hk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff (mul_ne_zero hQNk hPNk)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hpower :
      Q ^ Nat.choose k 2 * q ^ ((2 * N + 3) * k) / Q ^ (N * k) =
        q ^ (k * (k + 2)) := by
    have hsplit : q ^ ((2 * N + 3) * k) =
        q ^ (3 * k) * Q ^ (N * k) := by
      dsimp [Q]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hsplit]
    field_simp [hQNk]
    dsimp [Q]
    rw [← pow_mul, ← pow_add]
    congr 1
    have hchoose :=
      RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    nlinarith
  unfold endpointFourTerm finiteSourceTerm sourceInfiniteTerm
  dsimp only [Q]
  rw [hsolve]
  have hhammer : Upstream.finiteQPochhammer (q ^ 2) k =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) k := by
    simpa only using
      (RNotesQseries.qPoch_q_eq_qPochhammer (q ^ 2) k).symm
  rw [hhammer]
  dsimp only [Q] at hPNk hPk hQNk hpower ⊢
  field_simp [hPNk, hPk, hQNk]
  have hclear := (div_eq_iff hQNk).mp hpower
  have hclear' := congrArg (fun z : ℂ => z *
    (Upstream.finiteQPoch q (q ^ 2) k *
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) N)) hclear
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hclear'

/-- The transformed endpoint sum is the finite cutoff source sum. -/
theorem extendedFourSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedFourSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k := by
  unfold extendedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
  rw [extendedFourTerm_endpoint_eq q hq0 hq,
    endpointFourTerm_eq_finiteSourceTerm q hq0 hq N k hkN]

/-! ## Signed finite theta side -/

/-- The source theta kernel is Entry 4.2.11's kernel with its alternating
sign restored. -/
noncomputable def finiteThetaTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k *
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.finiteThetaTerm q N k

/-- The signed left endpoint reduces termwise to the new finite theta kernel. -/
theorem extendedEightTerm_endpoint_eq_finiteThetaTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    (1 + q) * extendedEightTerm q 0 N k = finiteThetaTerm q N k := by
  unfold extendedEightTerm finiteThetaTerm
  calc
    (1 + q) * ((-1 : ℂ) ^ k *
        RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightTerm q 0 N k) =
      (-1 : ℂ) ^ k * ((1 + q) *
        RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightTerm q 0 N k) := by
          ring
    _ = (-1 : ℂ) ^ k *
        RNotes.PartII.Chapter04.Entry_4_2_11.Watson.finiteThetaTerm q N k := by
      rw [RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightTerm_endpoint_eq_finiteThetaTerm
        q hq0 hq N k hk]

/-- The signed finite left sum is the finite theta sum. -/
theorem extendedEightSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    (1 + q) * extendedEightSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k := by
  rw [extendedEightSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact extendedEightTerm_endpoint_eq_finiteThetaTerm q hq0 hq N k
    (by have := Finset.mem_range.mp hk; omega)

/-- The finite Watson identity after both endpoint sums are normalized to the
two summands printed in Entry 4.2.14. -/
theorem finiteWatsonEndpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) =
      (1 + q) *
        (Upstream.finiteQPoch (q ^ 4) (q ^ 2) N /
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) N) *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) := by
  rw [← extendedEightSum_endpoint_eq q hq0 hq,
    ← extendedFourSum_endpoint_eq q hq0 hq,
    ← RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedPrefactor_endpoint_eq q]
  rw [extendedFiniteIdentity_endpoint q hq0 hq N]
  ring

/-! ## Passage to the infinite identity -/

/-- The alternating theta-like summand on the left of Entry 4.2.14. -/
noncomputable def thetaInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k *
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaInfiniteTerm q k

/-- The common theta cutoff coefficient multiplies the signed kernel. -/
noncomputable def thetaCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaCutoffCoeff q N k *
    thetaInfiniteTerm q k

/-- The alternating theta-like series is absolutely summable on `|q|<1`. -/
theorem thetaInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) : Summable (thetaInfiniteTerm q) := by
  have hmajor :=
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaInfiniteTerm_summable q hq
  apply hmajor.norm.of_norm_bounded
  intro k
  rw [thetaInfiniteTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]

/-- Dominated convergence removes the common finite theta cutoff. -/
theorem thetaCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, thetaCutoffTerm q N k) atTop
      (nhds (∑' k : ℕ, thetaInfiniteTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ :=
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.exists_thetaCutoffCoeff_norm_bound q hq
  have hbound : Summable (fun k : ℕ => C * ‖thetaInfiniteTerm q k‖) :=
    (thetaInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
  · intro k
    have hk :=
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaCutoffCoeff_tendsto q hq k
    simpa [thetaCutoffTerm] using hk.mul_const (thetaInfiniteTerm q k)
  · exact Eventually.of_forall fun N k => by
      rw [thetaCutoffTerm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

/-- Extending the finite theta sum by zero identifies it with the cutoff
`tsum` on the fixed index type `ℕ`. -/
theorem finiteThetaSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) =
      ∑' k : ℕ, thetaCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    simp [finiteThetaTerm, thetaCutoffTerm, thetaInfiniteTerm,
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.finiteThetaTerm,
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaCutoffCoeff,
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaInfiniteTerm, hkN]
    ring
  · intro k hk
    have hkN : ¬ k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [thetaCutoffTerm,
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaCutoffCoeff, hkN]

/-- The signed finite theta sums converge to the printed theta-like series. -/
theorem finiteThetaSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) atTop
      (nhds (∑' k : ℕ, thetaInfiniteTerm q k)) := by
  simpa only [finiteThetaSum_eq_cutoff_tsum] using
    thetaCutoffTerm_tsum_tendsto q hq

/-- The source summand multiplied by the standard zero-extended cutoff. -/
noncomputable def sourceCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff q N k * sourceInfiniteTerm q k

private theorem sourcePower_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (k * (k + 2)) = thetaNatTerm (q ^ 3) (q ^ 2) k := by
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have hchoose :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  nlinarith

/-- The printed source series is absolutely summable on `|q|<1`. -/
theorem sourceInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) : Summable (sourceInfiniteTerm q) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  obtain ⟨C₀, hC₀⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hQ
  have hdenInf : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hQ hdenInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hC₁ 0)
  have hmajor : Summable (fun k : ℕ =>
      (C₀ * C₁ ^ 2) * ‖thetaNatTerm (q ^ 3) (q ^ 2) k‖) :=
    (summable_thetaNatTerm (q ^ 3) (q ^ 2) hQ).norm.mul_left
      (C₀ * C₁ ^ 2)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourcePower_eq_thetaNatTerm, div_eq_mul_inv, ← inv_pow,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow]
  calc
    _ = (‖Upstream.finiteQPoch q (q ^ 2) k‖ *
        ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) k)⁻¹‖ ^ 2) *
          ‖thetaNatTerm (q ^ 3) (q ^ 2) k‖ := by ring
    _ ≤ (C₀ * C₁ ^ 2) * ‖thetaNatTerm (q ^ 3) (q ^ 2) k‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hden :
          ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) k)⁻¹‖ ^ 2 ≤ C₁ ^ 2 := by
        simpa [pow_two] using mul_le_mul (hC₁ k) (hC₁ k)
          (norm_nonneg _) hC₁0
      exact mul_le_mul (hC₀ k) hden (sq_nonneg _) hC₀0

/-- Dominated convergence removes the terminating cutoff from the source
series. -/
theorem sourceCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, sourceCutoffTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ := exists_mockCutoffCoeff_norm_bound q hq
  have hbound : Summable (fun k : ℕ => C * ‖sourceInfiniteTerm q k‖) :=
    (sourceInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => by simpa [sourceCutoffTerm] using
      (mockCutoffCoeff_tendsto q hq k).mul_const (sourceInfiniteTerm q k))
  exact Eventually.of_forall fun N k => by
    rw [sourceCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

/-- Extending the terminating source sum by zero identifies it with the
cutoff `tsum` on the fixed index type `ℕ`. -/
theorem finiteSourceSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) =
      ∑' k : ℕ, sourceCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    simp [finiteSourceTerm, sourceCutoffTerm, mockCutoffCoeff, hkN,
      div_eq_mul_inv]
  · intro k hk
    have hkN : ¬ k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [sourceCutoffTerm, mockCutoffCoeff, hkN]

/-- The finite transformed sums converge to the printed unilateral series. -/
theorem finiteSourceSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  simpa only [finiteSourceSum_eq_cutoff_tsum] using
    sourceCutoffTerm_tsum_tendsto q hq

/-- Taking the terminating index to infinity gives the exact Watson bridge
between the alternating theta kernel and the Entry 4.2.14 source series. -/
theorem watsonLimitIdentity
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, thetaInfiniteTerm q k) =
      ((1 + q) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (q ^ 3) (q ^ 2))) *
        (∑' k : ℕ, sourceInfiniteTerm q k) := by
  have hleft := finiteThetaSum_tendsto q hq
  have hright :=
    (RNotes.PartII.Chapter04.Entry_4_2_11.Watson.specializedPrefactor_tendsto q hq).mul
    (finiteSourceSum_tendsto q hq)
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun N =>
      (finiteWatsonEndpoint q hq0 hq N).symm))

end RNotes.PartII.Chapter04.Entry_4_2_14.Watson


