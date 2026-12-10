-- Prove2me | Definitions.hex_fa.hex_7a.Def_RNotes_PartII_Chapter04_Entry_4_2_11_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_11_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:40:59.542386+00:00
-- url     : https://prove2.me/theorems/fa7aefec-0139-5f70-a0b7-c90e4e983192
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_11_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_11_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_11_Watson of the rnote repository at 968ff9e5.

import Definitions.hex_70.hex_d2.Def_RNotes_PartII_Chapter04_Entry_4_2_10_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.11: finite Watson specialization

The source uses Watson's terminating transformation at base `Q=q^2` with
`a=Q`, `b=-Q`, `d=q`, and two parameters tending to infinity.  Homogeneous
coordinates retain the two reciprocal Pochhammer limits before the common
scale is set to zero.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_11.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

attribute [fun_prop]
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.continuous_qPoch_parameter
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.continuous_scaledInverseParameterDeformation_pair

/-- The homogeneous terminating `8phi7` coefficient.  The two scaled
deformations encode the two parameters that the source sends to infinity. -/
noncomputable def extendedEightTerm
    (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  (1 - Q * Q ^ (2 * k)) / (1 - Q) *
    ((Upstream.finiteQPoch Q Q k * Upstream.finiteQPoch (-Q) Q k *
        scaledInverseParameterDeformation Q 1 t k ^ 2 *
        Upstream.finiteQPoch q Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ N) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch (-Q) Q k *
        Upstream.finiteQPoch (Q ^ 2 * t) Q k *
        Upstream.finiteQPoch (q ^ 3) Q k *
        Upstream.finiteQPoch (Q ^ 2 * t) Q k *
        Upstream.finiteQPoch (Q ^ (N + 2)) Q k)) *
    (-q ^ (2 * N + 5)) ^ k

noncomputable def extendedEightSum
    (q t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedEightTerm q t N k

/-- The homogeneous transformed `4phi3` coefficient.  Its endpoint already
contains the sign-paired denominator that becomes `(q^4;q^4)_k`. -/
noncomputable def extendedFourTerm
    (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch q Q k *
      scaledInverseParameterDeformation Q 1 t k *
      Upstream.finiteQPoch (-Q * t) Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (-Q) Q k *
      Upstream.finiteQPoch (Q ^ 2 * t) Q k *
      scaledInverseParameterDeformation Q (q * Q⁻¹ ^ (N + 1)) t k) *
    Q ^ k

noncomputable def extendedFourSum
    (q t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedFourTerm q t N k

/-- The finite Watson prefactor in homogeneous coordinates. -/
noncomputable def extendedPrefactor
    (q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q ^ 2) Q N *
      Upstream.finiteQPoch (q ^ 3 * t) Q N /
    (Upstream.finiteQPoch (q ^ 3) Q N *
      Upstream.finiteQPoch (Q ^ 2 * t) Q N)

noncomputable def extendedEightDenominator
    (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  (1 - Q) * Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch (-Q) Q k *
    Upstream.finiteQPoch (Q ^ 2 * t) Q k *
    Upstream.finiteQPoch (q ^ 3) Q k *
    Upstream.finiteQPoch (Q ^ 2 * t) Q k *
    Upstream.finiteQPoch (Q ^ (N + 2)) Q k

noncomputable def extendedFourDenominator
    (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPochhammer Q k *
    Upstream.finiteQPoch (-Q) Q k *
    Upstream.finiteQPoch (Q ^ 2 * t) Q k *
    scaledInverseParameterDeformation Q (q * Q⁻¹ ^ (N + 1)) t k

noncomputable def extendedPrefactorDenominator
    (q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (q ^ 3) Q N *
    Upstream.finiteQPoch (Q ^ 2 * t) Q N

/-- Away from the homogeneous endpoint, the continued coefficient is the
standard Watson coefficient with the source parameters. -/
theorem extendedEightTerm_eq_standard
    (q t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ht : t ≠ 0) :
    extendedEightTerm q t N k =
      watsonStandardEightPhiTerm
        (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) q (1 / t) N k := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hswap :
      watsonStandardEightPhiTerm Q Q (-Q) (1 / t) q (1 / t) N k =
        watsonStandardEightPhiTerm Q Q (-Q) (1 / t) (1 / t) q N k := by
    unfold watsonStandardEightPhiTerm
    ring
  have hone := watsonStandardEightPhiTerm_eq_homogeneous
    Q Q (-Q) (1 / t) q t N k (neg_ne_zero.mpr hQ0)
      (div_ne_zero one_ne_zero ht) hq ht
  have hhom := finitePoch_div_mul_pow_eq_scaledDeformation Q 1 t ht k
  simp only [one_div] at hhom
  have hc : Q * Q / (1 / t) = Q ^ 2 * t := by
    field_simp [ht]
  have hb : Q * Q / -Q = -Q := by
    field_simp [hQ0]
  have he : Q * Q / q = q ^ 3 := by
    dsimp [Q]
    field_simp [hq]
  have harg :
      Q ^ 2 * Q ^ (N + 2) / (-Q * (1 / t) * q) =
        (-q ^ (2 * N + 5)) * t := by
    dsimp [Q]
    field_simp [hq, ht]
    ring
  rw [hswap, hone]
  unfold extendedEightTerm watsonHomogeneousEightPhiTerm
  dsimp only [Q]
  rw [hb, hc, he, harg, mul_pow, ← hhom]
  simp only [Q, one_div]
  ring_nf

theorem extendedFourTerm_eq_standard
    (q t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ht : t ≠ 0) :
    extendedFourTerm q t N k =
      watsonStandardFourPhiTerm
        (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) q (1 / t) N k := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hswap :
      watsonStandardFourPhiTerm Q Q (-Q) (1 / t) q (1 / t) N k =
        watsonStandardFourPhiTerm Q Q (-Q) (1 / t) (1 / t) q N k := by
    unfold watsonStandardFourPhiTerm
    ring
  have hhom := watsonStandardFourPhiTerm_eq_homogeneous
    Q Q (-Q) (1 / t) q t N k hQ0 ht
  have hc : Q * Q / (1 / t) = Q ^ 2 * t := by
    field_simp [ht]
  have hb : Q * Q / -Q = -Q := by
    field_simp [hQ0]
  have hbc : Q * Q / (-Q * (1 / t)) = -Q * t := by
    field_simp [hQ0, ht]
  have hC : q * Q⁻¹ ^ N / Q = q * Q⁻¹ ^ (N + 1) := by
    field_simp [hQ0]
    rw [pow_succ]
    field_simp [hQ0]
  rw [hswap, hhom]
  unfold extendedFourTerm watsonHomogeneousFourPhiTerm
  dsimp only [Q]
  rw [hb, hc, hbc, hC]
  simp only [Q]
  ring

theorem extendedPrefactor_eq_standard
    (q t : ℂ) (N : ℕ) (hq : q ≠ 0) (ht : t ≠ 0) :
    extendedPrefactor q t N =
      watsonStandardPrefactor (q ^ 2) (q ^ 2) q (1 / t) N := by
  let Q := q ^ 2
  have hswap :
      watsonStandardPrefactor Q Q q (1 / t) N =
        watsonStandardPrefactor Q Q (1 / t) q N := by
    unfold watsonStandardPrefactor
    ring
  have hhom := watsonStandardPrefactor_eq_homogeneous
    Q Q q t N hq ht
  have hq3 : Q * Q / q = q ^ 3 := by
    dsimp [Q]
    field_simp [hq]
  have hq3t : Q * Q * t / q = q ^ 3 * t := by
    dsimp [Q]
    field_simp [hq]
  rw [hswap, hhom]
  unfold extendedPrefactor watsonHomogeneousPrefactor
  dsimp only [Q]
  rw [hq3, hq3t]
  ring

/-!
## Endpoint regularity

The disk condition makes every static finite product nonzero.  The scaled
reciprocal denominator has a nonzero signed-triangular endpoint when `q` is
nonzero, so ordinary division remains valid at `t=0`.
-/

theorem extendedEightDenominator_endpoint_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedEightDenominator q 0 N k ≠ 0 := by
  let Q : ℂ := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have h1Q : 1 - Q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hQone
    rw [← hQone] at hQ
    norm_num at hQ
  have hQpoch : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : Upstream.finiteQPoch (q ^ 3) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) Q hq3norm hQ k
  have htailNorm : ‖Q ^ (N + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail : Upstream.finiteQPoch (Q ^ (N + 2)) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (Q ^ (N + 2)) Q htailNorm hQ k
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hproduct :
      Upstream.finiteQPoch Q Q k *
          Upstream.finiteQPoch (-Q) Q k *
          Upstream.finiteQPoch (Q ^ 2 * 0) Q k *
          Upstream.finiteQPoch (q ^ 3) Q k *
          Upstream.finiteQPoch (Q ^ 2 * 0) Q k *
          Upstream.finiteQPoch (Q ^ (N + 2)) Q k ≠ 0 := by
    simpa using mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero hQpoch hnegQ) hzero) hq3) hzero) htail
  unfold extendedEightDenominator
  dsimp only [Q]
  simpa [mul_assoc] using mul_ne_zero h1Q hproduct

theorem extendedFourDenominator_endpoint_ne_zero
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourDenominator q 0 N k ≠ 0 := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hC : q * Q⁻¹ ^ (N + 1) ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero _ (inv_ne_zero hQ0))
  have hdeform :
      scaledInverseParameterDeformation Q (q * Q⁻¹ ^ (N + 1)) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hQ0)
  unfold extendedFourDenominator
  dsimp only [Q]
  simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero hhammer hnegQ) hzero) hdeform

theorem extendedPrefactorDenominator_endpoint_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedPrefactorDenominator q 0 N ≠ 0 := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : Upstream.finiteQPoch (q ^ 3) (q ^ 2) N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) (q ^ 2) hq3norm hQ N
  have hzero : Upstream.finiteQPoch (0 : ℂ) (q ^ 2) N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  unfold extendedPrefactorDenominator
  simpa using mul_ne_zero hq3 hzero

theorem continuousAt_extendedEightTerm_endpoint
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt (fun t : ℂ => extendedEightTerm q t N k) 0 := by
  have hden := extendedEightDenominator_endpoint_ne_zero q hq N k
  have h1Q : 1 - q ^ 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hQone
    have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
    rw [← hQone] at hQ
    norm_num at hQ
  have hproduct :
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
          Upstream.finiteQPoch ((q ^ 2) ^ 2 * 0) (q ^ 2) k *
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
          Upstream.finiteQPoch ((q ^ 2) ^ 2 * 0) (q ^ 2) k *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 2)) (q ^ 2) k ≠ 0 := by
    unfold extendedEightDenominator at hden
    exact (mul_ne_zero_iff.mp (by simpa [mul_assoc] using hden)).2
  unfold extendedEightTerm
  dsimp only
  fun_prop (disch := first | exact h1Q | exact hproduct)

theorem continuousAt_extendedFourTerm_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourTerm q t N k) 0 := by
  have hden := extendedFourDenominator_endpoint_ne_zero q hq0 hq N k
  unfold extendedFourTerm
  dsimp only
  fun_prop (disch := simpa [extendedFourDenominator] using hden)

theorem continuousAt_extendedPrefactor_endpoint
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedPrefactor q t N) 0 := by
  have hden := extendedPrefactorDenominator_endpoint_ne_zero q hq N
  unfold extendedPrefactor
  dsimp only
  fun_prop (disch := simpa [extendedPrefactorDenominator] using hden)

theorem continuousAt_extendedEightSum_endpoint
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedEightSum q t N) 0 := by
  unfold extendedEightSum
  apply continuousAt_finset_sum
  intro k _hk
  exact continuousAt_extendedEightTerm_endpoint q hq N k

theorem continuousAt_extendedFourSum_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourSum q t N) 0 := by
  unfold extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  exact continuousAt_extendedFourTerm_endpoint q hq0 hq N k

/-- Regularity of the standard Watson specialization before the reciprocal
parameters reach their homogeneous endpoint. -/
def SpecializedRegularAt (q t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular
    (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) q (1 / t) N

theorem extendedFiniteIdentity_of_regular
    (q t : ℂ) (N : ℕ) (hq : q ≠ 0) (ht : t ≠ 0)
    (hreg : SpecializedRegularAt q t N) :
    extendedEightSum q t N =
      extendedPrefactor q t N * extendedFourSum q t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) q (1 / t) N hreg
  calc
    extendedEightSum q t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) q (1 / t) N k := by
      unfold extendedEightSum
      apply Finset.sum_congr rfl
      intro k _hk
      exact extendedEightTerm_eq_standard q t N k hq ht
    _ = watsonStandardPrefactor (q ^ 2) (q ^ 2) q (1 / t) N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) q (1 / t) N k := hwatson
    _ = extendedPrefactor q t N * extendedFourSum q t N := by
      rw [← extendedPrefactor_eq_standard q t N hq ht]
      unfold extendedFourSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact (extendedFourTerm_eq_standard q t N k hq ht).symm

/-- The canonical reciprocal scale avoids every conventional Watson pole at
each fixed terminating index.  This is the finite-exception content hidden by
the source notation `gamma, epsilon -> infinity`. -/
theorem eventually_specializedRegularAt_canonical
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt q ((q ^ 2) ^ (M + 1)) N := by
  let Q : ℂ := q ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hQ0
  have h1Q : 1 - Q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hQone
    rw [← hQone] at hQ
    norm_num at hQ
  have hqN : Upstream.finiteQPoch Q Q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ N
  have hQ2norm : ‖Q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  have haq : Upstream.finiteQPoch (Q ^ 2) Q (2 * N + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (Q ^ 2) Q hQ2norm hQ _
  have hnegQ : Upstream.finiteQPoch (-Q) Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ N
  have hqPoch : Upstream.finiteQPoch q Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ N
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : Upstream.finiteQPoch (q ^ 3) Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) Q hq3norm hQ N
  have hrecip := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q 1 1 hQ0 one_ne_zero one_ne_zero N
  have hQ2u := eventually_finiteQPoch_linear_ne_zero hu (Q ^ 2) Q N
  have hnegQu := eventually_finiteQPoch_linear_ne_zero hu (-Q) Q (N + 1)
  have hq3u := eventually_finiteQPoch_linear_ne_zero hu (q ^ 3) Q (N + 1)
  have hC : q * Q⁻¹ ^ (N + 1) ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero _ (inv_ne_zero hQ0))
  have hterm := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q (q * Q⁻¹ ^ (N + 1)) 1 hQ0 hC one_ne_zero N
  filter_upwards [hrecip, hQ2u, hnegQu, hq3u, hterm] with
      M hrecipM hQ2uM hnegQuM hq3uM htermM
  have hlowerB : Upstream.finiteQPoch (Q * Q / -Q) Q N ≠ 0 := by
    have hparam : Q * Q / -Q = -Q := by field_simp [hQ0]
    rw [hparam]
    exact hnegQ
  have hlowerC : Upstream.finiteQPoch (Q * Q / (1 / u M)) Q N ≠ 0 := by
    have hparam : Q * Q / (1 / u M) = Q ^ 2 * u M := by
      field_simp [hu0 M]
    rw [hparam]
    exact hQ2uM
  have hlowerD : Upstream.finiteQPoch (Q * Q / q) Q N ≠ 0 := by
    have hparam : Q * Q / q = q ^ 3 := by
      dsimp [Q]
      field_simp [hq0]
    rw [hparam]
    exact hq3
  have hbalanceBC :
      Upstream.finiteQPoch (Q * Q / (-Q * (1 / u M))) Q (N + 1) ≠ 0 := by
    have hparam : Q * Q / (-Q * (1 / u M)) = -Q * u M := by
      field_simp [hQ0, hu0 M]
    rw [hparam]
    exact hnegQuM
  have hbalanceDE :
      Upstream.finiteQPoch (Q * Q / (q * (1 / u M))) Q (N + 1) ≠ 0 := by
    have hparam : Q * Q / (q * (1 / u M)) = q ^ 3 * u M := by
      dsimp [Q]
      field_simp [hq0, hu0 M]
    rw [hparam]
    exact hq3uM
  have hterminating :
      Upstream.finiteQPoch (q * (1 / u M) * Q⁻¹ ^ N / Q) Q N ≠ 0 := by
    have hparam :
        q * (1 / u M) * Q⁻¹ ^ N / Q =
          (q * Q⁻¹ ^ (N + 1)) / (1 * u M) := by
      field_simp [hQ0, hu0 M]
      rw [pow_succ]
      field_simp [hQ0]
    rw [hparam]
    exact htermM
  have hrecipM' : Upstream.finiteQPoch (1 / u M) Q N ≠ 0 := by
    simpa using hrecipM
  unfold SpecializedRegularAt
  refine
    { scalars := ⟨hQ0, hQ0, neg_ne_zero.mpr hQ0,
        div_ne_zero one_ne_zero (hu0 M), hq0,
        div_ne_zero one_ne_zero (hu0 M), h1Q⟩
      qN := hqN
      aq2N1 := by
        convert haq using 1 <;> (try rfl) <;> dsimp [Q] <;> ring
      upperN := by
        simpa [u, Q] using And.intro hnegQ
          (And.intro hrecipM' (And.intro hqPoch hrecipM'))
      lowerN := ⟨hlowerB, hlowerC, hlowerD, hlowerC⟩
      balanceN1 := ⟨hbalanceBC, hbalanceDE⟩
      terminatingFourN := hterminating }

/-- Continuity transports the regular terminating Watson identity to the
simultaneous reciprocal endpoint. -/
theorem extendedFiniteIdentity_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedEightSum q 0 N =
      extendedPrefactor q 0 N * extendedFourSum q 0 N := by
  let u : ℕ → ℂ := fun M => (q ^ 2) ^ (M + 1)
  obtain ⟨hu, hu0⟩ := canonicalTauPath_eventually hq0 hq
  have hreg := eventually_specializedRegularAt_canonical q hq0 hq N
  have heq : ∀ᶠ M in atTop,
      extendedEightSum q (u M) N =
        extendedPrefactor q (u M) N * extendedFourSum q (u M) N := by
    filter_upwards [hreg] with M hM
    exact extendedFiniteIdentity_of_regular q (u M) N hq0 (hu0 M) hM
  have hleft :=
    (continuousAt_extendedEightSum_endpoint q hq N).tendsto.comp hu
  have hpref :=
    (continuousAt_extendedPrefactor_endpoint q hq N).tendsto.comp hu
  have hfour :=
    (continuousAt_extendedFourSum_endpoint q hq0 hq N).tendsto.comp hu
  exact tendsto_nhds_unique hleft
    ((hpref.mul hfour).congr' (heq.mono fun _ h => h.symm))

end RNotes.PartII.Chapter04.Entry_4_2_11.Watson


