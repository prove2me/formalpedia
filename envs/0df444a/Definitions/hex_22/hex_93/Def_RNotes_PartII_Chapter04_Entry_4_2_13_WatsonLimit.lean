-- Prove2me | Definitions.hex_22.hex_93.Def_RNotes_PartII_Chapter04_Entry_4_2_13_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_13_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:14:38.858842+00:00
-- url     : https://prove2.me/theorems/22931edb-fe57-561c-93f9-c22147278217
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_13_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_13_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_13_WatsonLimit of the rnote repository at ff7e780a.

import Definitions.hex_8f.hex_d8.Def_RNotes_PartII_Chapter04_Entry_4_2_13_Watson
import Definitions.hex_4a.hex_65.Def_RNotes_PartII_Chapter04_Entry_4_2_11_WatsonLimit
import Definitions.hex_b4.hex_af.Def_RNotes_PartII_Chapter01_Entry_1_7_2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.13: Watson endpoint and terminating limit

The parameter exchange leaves Entry 4.2.11's finite theta kernel unchanged.
At the new transformed endpoint, the odd Euler denominator contributes the
factor `1-q`; together with the source's factor `1+q`, this converts Watson's
finite product into the quotient that tends to
`(q^2;q^2)_infinity/(-q^2;q^2)_infinity`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_13.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-! ## Endpoint algebra -/

/-- The transformed Watson summand after both reciprocal scales reach zero,
before the terminating parameter is rewritten as an Euler cutoff. -/
noncomputable def endpointFourTerm (q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch (-Q) Q k * (-1 : ℂ) ^ k * Q ^ k /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (q ^ 3) Q k * (Q⁻¹ ^ N) ^ k)

/-- The unilateral summand printed in Entry 4.2.13. -/
noncomputable def sourceInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k * q ^ (k * (k + 1)) /
    Upstream.finiteQPoch q q (2 * k + 1)

/-- The printed summand multiplied by the terminating Euler cutoff. -/
noncomputable def finiteSourceTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k)) *
    sourceInfiniteTerm q k

/-- Evaluating both polynomial deformations gives the explicit transformed
endpoint coefficient. -/
theorem extendedFourTerm_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourTerm q 0 N k = endpointFourTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : Upstream.finiteQPoch (q ^ 3) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) Q hq3norm hQ k
  have htri : Q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hQ0
  have hQN : (Q⁻¹ ^ N) ^ k ≠ 0 :=
    pow_ne_zero k (pow_ne_zero N (inv_ne_zero hQ0))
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
  dsimp only [Q] at hhammer hq3 htri hQN ⊢
  field_simp [hhammer, hq3, htri, hQN]

/-- The odd Euler split shows that the transformed endpoint is `1-q` times
the source summand and its standard cutoff. -/
theorem endpointFourTerm_eq_scaledFiniteSourceTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm q N k = (1 - q) * finiteSourceTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hPNk : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hPk : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : Upstream.finiteQPoch (q ^ 3) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) Q hq3norm hQ k
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have hQinvNk : (Q⁻¹ ^ N) ^ k ≠ 0 :=
    pow_ne_zero k (pow_ne_zero N (inv_ne_zero hQ0))
  have hterm := terminatingParameter_cleared Q hQ0 N k hk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff (mul_ne_zero hQNk hPNk)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hcancel : (Q⁻¹ ^ N) ^ k * Q ^ (N * k) = 1 := by
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hQ0, one_pow]
  have hpower : Q ^ Nat.choose k 2 * Q ^ k = q ^ (k * (k + 1)) := by
    dsimp [Q]
    rw [← pow_add, ← pow_mul]
    congr 1
    have hchoose :=
      RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    nlinarith
  have hodd := RNotes.PartII.Chapter01.Entry_1_7_2.finiteQPoch_odd q q k
  have hshift := finiteQPoch_parameter_shift q Q k
  have hqQ : q * Q = q ^ 3 := by dsimp [Q]; ring
  rw [hqQ] at hshift
  have hoddSplit :
      Upstream.finiteQPoch q q (2 * k + 1) =
        (1 - q) * Upstream.finiteQPoch Q Q k *
          Upstream.finiteQPoch (q ^ 3) Q k := by
    rw [hodd]
    calc
      Upstream.finiteQPoch q Q k * Upstream.finiteQPoch (q * q) Q k *
            (1 - q * Q ^ k) =
          Upstream.finiteQPoch Q Q k *
            (Upstream.finiteQPoch q Q k * (1 - q * Q ^ k)) := by
              dsimp [Q]
              ring
      _ = Upstream.finiteQPoch Q Q k *
            ((1 - q) * Upstream.finiteQPoch (q ^ 3) Q k) := by
              rw [hshift]
              ring
      _ = _ := by ring
  have h1q : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hq1
    have hnorm : ‖q‖ = 1 := by rw [← hq1]; norm_num
    linarith
  unfold endpointFourTerm finiteSourceTerm sourceInfiniteTerm
  dsimp only [Q]
  rw [hsolve, hoddSplit]
  have hhammer : Upstream.finiteQPoch Q Q k =
      Upstream.finiteQPochhammer Q k := by
    simpa only using RNotesQseries.qPoch_q_eq_qPochhammer Q k
  rw [← hhammer]
  dsimp only [Q] at hPNk hPk hq3 hQNk hQinvNk hcancel hpower ⊢
  field_simp [hPNk, hPk, hq3, hQNk, hQinvNk, h1q]
  simp only [one_div]
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [pow_two, ← mul_pow]
    norm_num
  rw [hsign, one_mul]
  calc
    (q ^ 2) ^ Nat.choose k 2 *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k * (q ^ 2) ^ k =
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
          ((q ^ 2) ^ Nat.choose k 2 * (q ^ 2) ^ k) := by ring
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
          q ^ (k * (k + 1)) := by rw [hpower]
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) N * (q ^ 2) ^ (N * k) *
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
          ((q ^ 2)⁻¹ ^ N) ^ k * q ^ (k * (k + 1)) := by
      have hcancelled :
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) N * (q ^ 2) ^ (N * k) *
                Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
                ((q ^ 2)⁻¹ ^ N) ^ k * q ^ (k * (k + 1)) =
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
                Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
                q ^ (k * (k + 1)) := by
        calc
          _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
                Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
                (((q ^ 2)⁻¹ ^ N) ^ k * (q ^ 2) ^ (N * k)) *
                q ^ (k * (k + 1)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      simpa only [one_div] using hcancelled.symm

/-- At the endpoint Watson's raw finite prefactor is
`(q^4;q^2)_N/(-q^2;q^2)_N`. -/
theorem extendedPrefactor_endpoint_eq (q : ℂ) (N : ℕ) :
    extendedPrefactor q 0 N =
      Upstream.finiteQPoch (q ^ 4) (q ^ 2) N /
        Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) N := by
  unfold extendedPrefactor
  simp [Upstream.finiteQPoch]
  congr 2 <;> ring

/-- The transformed finite sum is `1-q` times the cutoff source sum. -/
theorem extendedFourSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedFourSum q 0 N =
      (1 - q) * ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k := by
  unfold extendedFourSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
  rw [extendedFourTerm_endpoint_eq q hq0 hq,
    endpointFourTerm_eq_scaledFiniteSourceTerm q hq0 hq N k hkN]

/-- The finite Watson identity after both sides have been reduced to their
Entry 4.2.13 endpoint forms. -/
theorem finiteWatsonEndpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.finiteThetaTerm q N k) =
      (1 - q ^ 2) *
        (Upstream.finiteQPoch (q ^ 4) (q ^ 2) N /
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) N) *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) := by
  rw [← RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightSum_endpoint_eq
      q hq0 hq]
  rw [extendedFiniteIdentity_endpoint q hq0 hq N,
    extendedPrefactor_endpoint_eq,
    extendedFourSum_endpoint_eq q hq0 hq]
  ring

/-! ## Passage to the infinite identity -/

/-- The zero-extended source summand on the fixed index type `ℕ`. -/
noncomputable def sourceCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff q N k * sourceInfiniteTerm q k

private theorem sourcePower_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (k * (k + 1)) = thetaNatTerm (q ^ 2) (q ^ 2) k := by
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
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-(q ^ 2)) (q ^ 2) hQ
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hqInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) 0)).trans (hC₀ 0)
  have hmajor : Summable (fun k : ℕ =>
      (C₀ * C₁) * ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖) :=
    (summable_thetaNatTerm (q ^ 2) (q ^ 2) hQ).norm.mul_left (C₀ * C₁)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourcePower_eq_thetaNatTerm,
    div_eq_mul_inv, norm_mul, norm_mul]
  calc
    ‖Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k‖ *
          ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ *
          ‖(Upstream.finiteQPoch q q (2 * k + 1))⁻¹‖ =
        (‖Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k‖ *
          ‖(Upstream.finiteQPoch q q (2 * k + 1))⁻¹‖) *
            ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ := by ring
    _ ≤ (C₀ * C₁) * ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₀ k) (hC₁ (2 * k + 1)) (norm_nonneg _) hC₀0)
        (norm_nonneg _)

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

/-- Extending the terminating sum by zero expresses it as a `tsum` on the
fixed index type `ℕ`. -/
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

/-- The terminating transformed sums converge to the unilateral series
printed in Entry 4.2.13. -/
theorem finiteSourceSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  simpa only [finiteSourceSum_eq_cutoff_tsum] using
    sourceCutoffTerm_tsum_tendsto q hq

/-- The complete finite prefactor tends to the ordinary product quotient
appearing when the printed identity is denominator-cleared. -/
theorem specializedPrefactor_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => (1 - q ^ 2) *
      (Upstream.finiteQPoch (q ^ 4) (q ^ 2) N /
        Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) N)) atTop
      (nhds ((1 - q ^ 2) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (-(q ^ 2)) (q ^ 2)))) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hden : qPochhammerInfinity (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-(q ^ 2)) (q ^ 2) (by simpa using hQ) hQ
  exact tendsto_const_nhds.mul
    ((tendsto_finiteQPoch_atTop (q ^ 4) (q ^ 2) hQ).div
      (tendsto_finiteQPoch_atTop (-(q ^ 2)) (q ^ 2) hQ) hden)

/-- Taking the terminating index to infinity gives the exact Watson bridge
between the reused theta kernel and the Entry 4.2.13 source series. -/
theorem watsonLimitIdentity
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' k : ℕ,
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaInfiniteTerm q k) =
      ((1 - q ^ 2) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (-(q ^ 2)) (q ^ 2))) *
        (∑' k : ℕ, sourceInfiniteTerm q k) := by
  have hleft :=
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.finiteThetaSum_tendsto q hq
  have hright := (specializedPrefactor_tendsto q hq).mul
    (finiteSourceSum_tendsto q hq)
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun N =>
      (finiteWatsonEndpoint q hq0 hq N).symm))

end RNotes.PartII.Chapter04.Entry_4_2_13.Watson


