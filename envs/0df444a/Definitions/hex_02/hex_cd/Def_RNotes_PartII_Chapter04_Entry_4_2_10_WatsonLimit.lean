-- Prove2me | Definitions.hex_02.hex_cd.Def_RNotes_PartII_Chapter04_Entry_4_2_10_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_10_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:40:59.143412+00:00
-- url     : https://prove2.me/theorems/02cd1f89-4e99-5f3f-847f-5735db4fc83f
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_10_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_10_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_10_WatsonLimit of the rnote repository at 968ff9e5.

import Definitions.hex_70.hex_d2.Def_RNotes_PartII_Chapter04_Entry_4_2_10_Watson
import Definitions.hex_f0.hex_ae.Def_RNotes_PartII_Chapter04_Entry_4_2_7_WatsonLimit
import Definitions.hex_b4.hex_af.Def_RNotes_PartII_Chapter01_Entry_1_7_2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.10: Watson endpoint and terminating limit

The exchanged Watson parameters leave the finite theta side unchanged.  The
new transformed side is reduced to the source summand with an Euler cutoff,
and both cutoff and finite prefactor are then passed to infinity.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_10.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-!
## Endpoint algebra

At the homogeneous endpoint the transformed Watson summand contains a
terminating parameter `Q^(-N)`.  Clearing that parameter and splitting the
even and odd Euler factors produces the source summand together with the
standard cutoff `(Q;Q)_N/(Q;Q)_(N-k)`.
-/

/-- The transformed Watson summand after the reciprocal scales have reached
zero, before the terminating parameter is rewritten as an Euler cutoff. -/
noncomputable def endpointFourTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch (-1) Q k * (-1 : ℂ) ^ k * Q ^ k /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch q Q k * (Q⁻¹ ^ N) ^ k)

/-- The infinite summand printed in Entry 4.2.10. -/
noncomputable def sourceInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  Upstream.finiteQPoch (-1) (q ^ 2) k * q ^ (k * (k + 1)) /
    Upstream.finiteQPoch q q (2 * k)

/-- The source summand multiplied by the finite Euler cutoff arising from the
terminating Watson parameter. -/
noncomputable def finiteSourceTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k)) *
    sourceInfiniteTerm q k

/-- Evaluating both homogeneous reciprocal-parameter factors at zero gives
the explicit endpoint summand. -/
theorem extendedFourTerm_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourTerm q 1 0 N k = endpointFourTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hqPoch : Upstream.finiteQPoch q Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
  have htri : Q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hQ0
  have hQN : (Q⁻¹ ^ N) ^ k ≠ 0 :=
    pow_ne_zero k (pow_ne_zero N (inv_ne_zero hQ0))
  unfold extendedFourTerm endpointFourTerm
  dsimp only [Q]
  rw [scaledInverseParameterDeformation_at_zero,
    scaledInverseParameterDeformation_at_zero]
  simp only [one_mul, mul_zero, neg_div]
  field_simp [hhammer, hqPoch, htri, hQN]

/-- The terminating-parameter formula and the even/odd Pochhammer split turn
the endpoint summand into the source summand times its Euler cutoff. -/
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
  have hqk : Upstream.finiteQPoch q Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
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
  have hevenOdd :=
    RNotes.PartII.Chapter01.Entry_1_7_2.finiteQPoch_even_odd q q k
  rw [show q * q = Q by dsimp [Q]; ring] at hevenOdd
  unfold endpointFourTerm finiteSourceTerm sourceInfiniteTerm
  dsimp [Q] at hsolve hevenOdd ⊢
  rw [hsolve]
  rw [hevenOdd]
  have hhammer : Upstream.finiteQPoch Q Q k =
      Upstream.finiteQPochhammer Q k := by
    simpa only using RNotesQseries.qPoch_q_eq_qPochhammer Q k
  rw [← hhammer]
  dsimp only [Q] at hPNk hPk hqk hQNk hQinvNk hcancel hpower ⊢
  field_simp [hPNk, hPk, hqk, hQNk, hQinvNk]
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [pow_two, ← mul_pow]
    norm_num
  rw [hsign, one_mul]
  calc
    (q ^ 2) ^ Nat.choose k 2 *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (-1) (q ^ 2) k * (q ^ 2) ^ k =
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (-1) (q ^ 2) k *
          ((q ^ 2) ^ Nat.choose k 2 * (q ^ 2) ^ k) := by ring
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (-1) (q ^ 2) k *
          q ^ (k * (k + 1)) := by rw [hpower]
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          (q ^ 2) ^ (N * k) *
          Upstream.finiteQPoch (-1) (q ^ 2) k *
          ((1 / (q ^ 2)) ^ N) ^ k * q ^ (k * (k + 1)) := by
      have hcancelled :
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
              (q ^ 2) ^ (N * k) *
              Upstream.finiteQPoch (-1) (q ^ 2) k *
              ((q ^ 2)⁻¹ ^ N) ^ k * q ^ (k * (k + 1)) =
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
              Upstream.finiteQPoch (-1) (q ^ 2) k *
              q ^ (k * (k + 1)) := by
        calc
          _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
                Upstream.finiteQPoch (-1) (q ^ 2) k *
                (((q ^ 2)⁻¹ ^ N) ^ k * (q ^ 2) ^ (N * k)) *
                q ^ (k * (k + 1)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      simpa only [one_div] using hcancelled.symm

/-- At the endpoint Watson's prefactor is the finite quotient
`(Q;Q)_N/(-Q;Q)_N`. -/
theorem extendedPrefactor_endpoint_eq
    (q : ℂ) (N : ℕ) :
    extendedPrefactor q 1 0 N =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) N := by
  unfold extendedPrefactor
  simp [Upstream.finiteQPoch]

/-- The entire transformed finite sum is the cutoff version of the source
series. -/
theorem extendedFourSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedFourSum q 1 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k := by
  unfold extendedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedFourTerm_endpoint_eq q hq0 hq,
    endpointFourTerm_eq_finiteSourceTerm q hq0 hq N k hkN]

/-- The finite Watson identity after both sides have been reduced to their
Entry 4.2.10 endpoint forms. -/
theorem finiteWatsonEndpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    1 + 2 * (∑ k ∈ Finset.range N,
      RNotes.PartII.Chapter04.Entry_4_2_7.Watson.finiteThetaTerm
        q N (k + 1)) =
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) N) *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) := by
  rw [← RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum_endpoint_eq
      q hq0 hq,
    ← extendedFourSum_endpoint_eq q hq0 hq,
    ← extendedPrefactor_endpoint_eq q]
  exact extendedFiniteIdentity_endpoint q hq0 hq N

/-!
## Passage to the infinite identity

The transformed sum is extended by zero beyond `N`.  Uniform Euler-cutoff
bounds and a quadratic theta majorant justify dominated convergence; the
finite prefactor converges separately to its ordinary infinite product
quotient.
-/

/-- The zero-extended source summand used to express each finite sum as a
single `tsum` on a fixed index type. -/
noncomputable def sourceCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff q N k * sourceInfiniteTerm q k

/-- The quadratic power in the source summand is a theta majorant at base
`q^2`; this is the analytic decay used below. -/
private theorem sourcePower_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (k * (k + 1)) = thetaNatTerm (q ^ 2) (q ^ 2) k := by
  unfold thetaNatTerm
  rw [show (q ^ 2) ^ k = q ^ (2 * k) by rw [← pow_mul]]
  rw [show (q ^ 2) ^ Nat.choose k 2 =
      q ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
  rw [← pow_add]
  congr 1
  have hchoose :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  nlinarith

/-- The source series is absolutely summable on the printed disk.  Bounded
finite Pochhammer numerators and reciprocal denominators reduce it to the
quadratically decaying theta series. -/
theorem sourceInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (sourceInfiniteTerm q) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  obtain ⟨C₀, hC₀⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-1) (q ^ 2) hQ
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hqInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch (-1) (q ^ 2) 0)).trans (hC₀ 0)
  have hmajor : Summable
      (fun k : ℕ => (C₀ * C₁) *
        ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖) :=
    (summable_thetaNatTerm (q ^ 2) (q ^ 2) hQ).norm.mul_left (C₀ * C₁)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourcePower_eq_thetaNatTerm,
    div_eq_mul_inv, norm_mul, norm_mul]
  calc
    ‖Upstream.finiteQPoch (-1) (q ^ 2) k‖ *
          ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ *
          ‖(Upstream.finiteQPoch q q (2 * k))⁻¹‖ =
        (‖Upstream.finiteQPoch (-1) (q ^ 2) k‖ *
          ‖(Upstream.finiteQPoch q q (2 * k))⁻¹‖) *
            ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ := by ring
    _ ≤ (C₀ * C₁) * ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₀ k) (hC₁ (2 * k)) (norm_nonneg _) hC₀0)
        (norm_nonneg _)

/-- For each fixed index, the Euler cutoff tends to one. -/
theorem sourceCutoffTerm_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => sourceCutoffTerm q N k) atTop
      (nhds (sourceInfiniteTerm q k)) := by
  simpa [sourceCutoffTerm] using
    (mockCutoffCoeff_tendsto q hq k).mul_const (sourceInfiniteTerm q k)

/-- Dominated convergence passes the zero-extended cutoff series to the
printed infinite source series. -/
theorem sourceCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, sourceCutoffTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ := exists_mockCutoffCoeff_norm_bound q hq
  have hbound : Summable
      (fun k : ℕ => C * ‖sourceInfiniteTerm q k‖) :=
    (sourceInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => sourceCutoffTerm_tendsto q hq k)
  exact Eventually.of_forall fun N k => by
    rw [sourceCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k)
      (norm_nonneg (sourceInfiniteTerm q k))

/-- The finite transformed sum is exactly the `tsum` of its zero extension. -/
theorem finiteSourceSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) =
      ∑' k : ℕ, sourceCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold finiteSourceTerm sourceCutoffTerm mockCutoffCoeff
    rw [if_pos hkN]
    simp only [div_eq_mul_inv]
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [sourceCutoffTerm, mockCutoffCoeff, hkN]

/-- The finite transformed sums converge to the source series. -/
theorem finiteSourceSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k)
      atTop (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  simpa only [finiteSourceSum_eq_cutoff_tsum] using
    sourceCutoffTerm_tsum_tendsto q hq

/-- The finite Watson prefactors converge to the quotient of nonzero Euler
products on the source disk. -/
theorem specializedPrefactor_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) N) atTop
      (nhds (qPochhammerInfinity (q ^ 2) (q ^ 2) /
        qPochhammerInfinity (-(q ^ 2)) (q ^ 2))) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hden : qPochhammerInfinity (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-(q ^ 2)) (q ^ 2) (by simpa using hQ) hQ
  exact (tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 2) hQ).div
    (tendsto_finiteQPoch_atTop (-(q ^ 2)) (q ^ 2) hQ) hden

/-- Taking `N` to infinity in the finite endpoint identity yields the exact
Watson bridge between the theta kernel and the Entry 4.2.10 source series. -/
theorem watsonLimitIdentity
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 + 2 * (∑' m : ℕ,
      RNotes.PartII.Chapter04.Entry_4_2_7.Watson.thetaPositiveTerm q m) =
      (qPochhammerInfinity (q ^ 2) (q ^ 2) /
        qPochhammerInfinity (-(q ^ 2)) (q ^ 2)) *
        (∑' k : ℕ, sourceInfiniteTerm q k) := by
  have hleft : Tendsto
      (fun N : ℕ => 1 + 2 *
        (∑ k ∈ Finset.range N,
          RNotes.PartII.Chapter04.Entry_4_2_7.Watson.finiteThetaTerm
            q N (k + 1))) atTop
      (nhds (1 + 2 * (∑' m : ℕ,
        RNotes.PartII.Chapter04.Entry_4_2_7.Watson.thetaPositiveTerm q m))) := by
    exact tendsto_const_nhds.add
      ((RNotes.PartII.Chapter04.Entry_4_2_7.Watson.finiteThetaSum_tendsto
        q hq).const_mul 2)
  have hright :=
    (specializedPrefactor_tendsto q hq).mul (finiteSourceSum_tendsto q hq)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N => (finiteWatsonEndpoint q hq0 hq N).symm

end RNotes.PartII.Chapter04.Entry_4_2_10.Watson


