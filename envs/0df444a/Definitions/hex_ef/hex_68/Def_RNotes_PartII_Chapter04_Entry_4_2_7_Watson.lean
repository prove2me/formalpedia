-- Prove2me | Definitions.hex_ef.hex_68.Def_RNotes_PartII_Chapter04_Entry_4_2_7_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_7_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:04.970505+00:00
-- url     : https://prove2.me/theorems/ef68f1b3-9de4-5ec3-a837-3c105e6aff26
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_7_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_7_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_7_Watson of the rnote repository at 10f18208.

import Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 4.2.7: finite Watson specialization

The source takes `gamma` and `epsilon` to infinity in Watson's terminating
transformation.  Along the diagonal `gamma=epsilon=1/t`, the two reciprocal
upper products on the `8phi7` side absorb the two powers of `t` in its
argument.  On the transformed `4phi3` side only `epsilon` remains as a
reciprocal upper parameter; its scale cancels against the reciprocal lower
parameter `q*Q^(-N)/(a*t)`.  The definitions below perform those cancellations
before setting `t=0`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_7.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-- The continued terminating `8phi7` summand on the diagonal reciprocal
path `c=e=1/t`, with the removable `a=1` quotient already combined with
`(a;Q)_k`. -/
noncomputable def extendedEightTerm
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  vwpContinuation a Q k *
    ((Upstream.finiteQPoch (-1) Q k *
        scaledInverseParameterDeformation Q 1 t k ^ 2 *
        Upstream.finiteQPoch q Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ N) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch (-a * Q) Q k *
        Upstream.finiteQPoch (a * Q * t) Q k *
        Upstream.finiteQPoch (a * q) Q k *
        Upstream.finiteQPoch (a * Q * t) Q k *
        Upstream.finiteQPoch (a * Q ^ (N + 1)) Q k)) *
    (-a ^ 2 * q ^ (2 * N + 3)) ^ k

noncomputable def extendedEightSum
    (q a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedEightTerm q a t N k

/-- The transformed `4phi3` summand after cancelling the common scale of
`(1/t;Q)_k` and `(q*Q^(-N)/(a*t);Q)_k`. -/
noncomputable def extendedFourTerm
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch q Q k *
      scaledInverseParameterDeformation Q 1 t k *
      Upstream.finiteQPoch (-a * Q * t) Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (-a * Q) Q k *
      Upstream.finiteQPoch (a * Q * t) Q k *
      scaledInverseParameterDeformation Q (q * Q⁻¹ ^ N / a) t k) *
    Q ^ k

noncomputable def extendedFourSum
    (q a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedFourTerm q a t N k

/-- Watson's finite prefactor after the reciprocal parameter is expressed in
the homogeneous coordinate `t`. -/
noncomputable def extendedPrefactor
    (q a t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (a * Q) Q N *
      Upstream.finiteQPoch (a * Q * t / q) Q N /
    (Upstream.finiteQPoch (a * q) Q N *
      Upstream.finiteQPoch (a * Q * t) Q N)

noncomputable def extendedEightDenominator
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch (-a * Q) Q k *
    Upstream.finiteQPoch (a * Q * t) Q k *
    Upstream.finiteQPoch (a * q) Q k *
    Upstream.finiteQPoch (a * Q * t) Q k *
    Upstream.finiteQPoch (a * Q ^ (N + 1)) Q k

noncomputable def extendedFourDenominator
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPochhammer Q k *
    Upstream.finiteQPoch (-a * Q) Q k *
    Upstream.finiteQPoch (a * Q * t) Q k *
    scaledInverseParameterDeformation Q (q * Q⁻¹ ^ N / a) t k

noncomputable def extendedPrefactorDenominator
    (q a t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (a * q) Q N *
    Upstream.finiteQPoch (a * Q * t) Q N

theorem extendedEightTerm_eq_standard
    (q a t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ht : t ≠ 0)
    (h1a : 1 - a ≠ 0) :
    extendedEightTerm q a t N k =
      watsonStandardEightPhiTerm
        a (q ^ 2) (-1) (1 / t) q (1 / t) N k := by
  let Q := q ^ 2
  have htInv : (1 / t : ℂ) ≠ 0 := div_ne_zero one_ne_zero ht
  have hswap :
      watsonStandardEightPhiTerm a Q (-1) (1 / t) q (1 / t) N k =
        watsonStandardEightPhiTerm a Q (-1) (1 / t) (1 / t) q N k := by
    unfold watsonStandardEightPhiTerm
    ring
  have hone := watsonStandardEightPhiTerm_eq_homogeneous
    a Q (-1) (1 / t) q t N k (by norm_num) htInv hq ht
  have hvwp := extendedHomogeneousEightPhiTerm_eq_homogeneous
    a Q (-1) (1 / t) q t N k h1a
  have hlower : a * Q / (1 / t) = a * Q * t := by
    field_simp [ht]
  have hargument :
      a ^ 2 * Q ^ (N + 2) / ((-1) * (1 / t) * q) =
        (-a ^ 2 * q ^ (2 * N + 3)) * t := by
    dsimp [Q]
    field_simp [hq, ht]
    ring
  have hhom := finitePoch_div_mul_pow_eq_scaledDeformation
    Q 1 t ht k
  simp only [one_div] at hhom
  simp only [Q] at hhom
  have hqdiv : a * Q / q = a * q := by
    dsimp [Q]
    field_simp [hq]
  have hQinv : Q⁻¹ ^ N = q⁻¹ ^ (2 * N) := by
    simp [Q, inv_pow, pow_mul]
  rw [hswap, hone, ← hvwp]
  unfold extendedEightTerm extendedHomogeneousEightPhiTerm
  dsimp only [Q]
  rw [hlower, hqdiv, hargument, mul_pow, ← hhom, hQinv]
  simp only [Q, one_div]
  ring_nf

theorem extendedFourTerm_eq_standard
    (q a t : ℂ) (N k : ℕ) (ha : a ≠ 0) (ht : t ≠ 0) :
    extendedFourTerm q a t N k =
      watsonStandardFourPhiTerm
        a (q ^ 2) (-1) (1 / t) q (1 / t) N k := by
  let Q := q ^ 2
  have hswap :
      watsonStandardFourPhiTerm a Q (-1) (1 / t) q (1 / t) N k =
        watsonStandardFourPhiTerm a Q (-1) (1 / t) (1 / t) q N k := by
    unfold watsonStandardFourPhiTerm
    ring
  have hhom := watsonStandardFourPhiTerm_eq_homogeneous
    a Q (-1) (1 / t) q t N k ha ht
  simp only [Q] at hhom
  have hc : a * Q / (1 / t) = a * Q * t := by
    field_simp [ht]
  have hbc : a * Q / ((-1) * (1 / t)) = -a * Q * t := by
    field_simp [ht]
  rw [hswap, hhom]
  unfold extendedFourTerm watsonHomogeneousFourPhiTerm
  dsimp only [Q]
  rw [hc, hbc]
  simp only [Q]
  ring_nf

theorem extendedPrefactor_eq_standard
    (q a t : ℂ) (N : ℕ) (hq : q ≠ 0) (ht : t ≠ 0) :
    extendedPrefactor q a t N =
      watsonStandardPrefactor a (q ^ 2) q (1 / t) N := by
  let Q := q ^ 2
  have hswap :
      watsonStandardPrefactor a Q q (1 / t) N =
        watsonStandardPrefactor a Q (1 / t) q N := by
    unfold watsonStandardPrefactor
    ring
  have hhom := watsonStandardPrefactor_eq_homogeneous
    a Q q t N hq ht
  have hquot : a * Q / q = a * q := by
    dsimp [Q]
    field_simp [hq]
  rw [hswap, hhom]
  unfold extendedPrefactor watsonHomogeneousPrefactor
  dsimp only [Q]
  rw [hquot]
  ring

theorem extendedEightDenominator_endpoint_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedEightDenominator q 1 0 N k ≠ 0 := by
  let Q := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hQpoch := finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ := finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q
    (by simpa) hQ k
  have hqPoch := finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
  have htailNorm : ‖Q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail := finiteQPoch_ne_zero_of_norm_lt_one
    (Q ^ (N + 1)) Q htailNorm hQ k
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  unfold extendedEightDenominator
  dsimp only [Q]
  simpa using mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero hQpoch hnegQ) hzero) hqPoch) hzero) htail

theorem extendedFourDenominator_endpoint_ne_zero
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourDenominator q 1 0 N k ≠ 0 := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hQpoch := finiteEulerPochhammer_ne_zero Q hQ k
  have hQhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hQpoch
  have hnegQ := finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q
    (by simpa) hQ k
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hC : q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero N (inv_ne_zero hQ0))
  have hdeform :
      scaledInverseParameterDeformation Q (q * Q⁻¹ ^ N) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hQ0)
  unfold extendedFourDenominator
  dsimp only [Q]
  simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero hQhammer hnegQ) hzero)
    hdeform

theorem extendedPrefactorDenominator_endpoint_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedPrefactorDenominator q 1 0 N ≠ 0 := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hqPoch := finiteQPoch_ne_zero_of_norm_lt_one
    q (q ^ 2) hq hQ N
  have hzero : Upstream.finiteQPoch (0 : ℂ) (q ^ 2) N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  unfold extendedPrefactorDenominator
  simpa using mul_ne_zero hqPoch hzero

theorem continuousAt_extendedEightTerm_endpointPath
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedEightTerm q (1 + t) t N k) 0 := by
  have hden := extendedEightDenominator_endpoint_ne_zero q hq N k
  unfold extendedEightTerm
  dsimp only
  fun_prop (disch := simpa [extendedEightDenominator] using hden)

theorem continuousAt_extendedFourTerm_endpointPath
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedFourTerm q (1 + t) t N k) 0 := by
  have hden := extendedFourDenominator_endpoint_ne_zero q hq0 hq N k
  unfold extendedFourTerm
  dsimp only
  fun_prop (disch := simpa [extendedFourDenominator] using hden)

theorem continuousAt_extendedPrefactor_endpointPath
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedPrefactor q (1 + t) t N) 0 := by
  have hden := extendedPrefactorDenominator_endpoint_ne_zero q hq N
  unfold extendedPrefactor
  dsimp only
  fun_prop (disch := simpa [extendedPrefactorDenominator] using hden)

theorem continuousAt_extendedEightSum_endpointPath
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedEightSum q (1 + t) t N) 0 := by
  unfold extendedEightSum
  apply continuousAt_finset_sum
  intro k _hk
  exact continuousAt_extendedEightTerm_endpointPath q hq N k

theorem continuousAt_extendedFourSum_endpointPath
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedFourSum q (1 + t) t N) 0 := by
  unfold extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  exact continuousAt_extendedFourTerm_endpointPath q hq0 hq N k

/-! ## Passage to the homogeneous endpoint -/

def SpecializedRegularAt
    (q a t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular a (q ^ 2) (-1) (1 / t) q (1 / t) N

theorem extendedFiniteIdentity_of_regular
    (q a t : ℂ) (N : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0)
    (h1a : 1 - a ≠ 0)
    (hreg : SpecializedRegularAt q a t N) :
    extendedEightSum q a t N =
      extendedPrefactor q a t N * extendedFourSum q a t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    a (q ^ 2) (-1) (1 / t) q (1 / t) N hreg
  calc
    extendedEightSum q a t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            a (q ^ 2) (-1) (1 / t) q (1 / t) N k := by
      apply Finset.sum_congr rfl
      intro k _hk
      exact extendedEightTerm_eq_standard q a t N k hq ht h1a
    _ = watsonStandardPrefactor a (q ^ 2) q (1 / t) N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            a (q ^ 2) (-1) (1 / t) q (1 / t) N k := hwatson
    _ = extendedPrefactor q a t N * extendedFourSum q a t N := by
      rw [← extendedPrefactor_eq_standard q a t N hq ht]
      unfold extendedFourSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact (extendedFourTerm_eq_standard q a t N k ha ht).symm

theorem extendedFiniteIdentity_endpoint_of_eventually_regular
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ)
    (u : ℕ → ℂ) (hu : Tendsto u atTop (nhds 0))
    (hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ 1 + u M ≠ 0 ∧
        SpecializedRegularAt q (1 + u M) (u M) N) :
    extendedEightSum q 1 0 N =
      extendedPrefactor q 1 0 N * extendedFourSum q 1 0 N := by
  have heq : ∀ᶠ M in atTop,
      extendedEightSum q (1 + u M) (u M) N =
        extendedPrefactor q (1 + u M) (u M) N *
          extendedFourSum q (1 + u M) (u M) N := by
    filter_upwards [hregular] with M hM
    have h1a : 1 - (1 + u M) ≠ 0 := by
      simpa using neg_ne_zero.mpr hM.1
    exact extendedFiniteIdentity_of_regular
      q (1 + u M) (u M) N hq0 hM.2.1 hM.1 h1a hM.2.2
  have hleft :=
    (continuousAt_extendedEightSum_endpointPath q hq N).tendsto.comp hu
  have hpref :=
    (continuousAt_extendedPrefactor_endpointPath q hq N).tendsto.comp hu
  have hfour :=
    (continuousAt_extendedFourSum_endpointPath q hq0 hq N).tendsto.comp hu
  have hleft' : Tendsto
      (fun M => extendedEightSum q (1 + u M) (u M) N)
      atTop (nhds (extendedEightSum q 1 0 N)) := by
    first | exact hleft | (have hsimpa_aux := hleft; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hleft; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hleft
  have hright' : Tendsto
      (fun M => extendedPrefactor q (1 + u M) (u M) N *
        extendedFourSum q (1 + u M) (u M) N)
      atTop (nhds (extendedPrefactor q 1 0 N *
        extendedFourSum q 1 0 N)) := by
    simpa using hpref.mul hfour
  exact tendsto_nhds_unique hleft'
    (hright'.congr' (heq.mono fun _ h => h.symm))

theorem eventually_specializedRegularAt_canonical
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt q
        (1 + (q ^ 2) ^ (M + 1)) ((q ^ 2) ^ (M + 1)) N := by
  let Q : ℂ := q ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  let a : ℕ → ℂ := fun M => 1 + u M
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hQ0
  have huNorm : ∀ M, ‖u M‖ < 1 := by
    intro M
    dsimp [u]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have ha0 : ∀ M, a M ≠ 0 := by
    intro M hzero
    have huEq : u M = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm huEq
    rw [norm_neg, norm_one] at hnorm
    linarith [huNorm M]
  have ha : Tendsto a atTop (nhds 1) := by
    simpa [a] using tendsto_const_nhds.add hu
  have hv : Tendsto (fun M => a M * u M) atTop (nhds 0) := by
    simpa using ha.mul hu
  have hv0 : ∀ M, a M * u M ≠ 0 :=
    fun M => mul_ne_zero (ha0 M) (hu0 M)
  have hqN : Upstream.finiteQPoch Q Q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ N
  have hAQ : Upstream.finiteQPoch Q Q (2 * N + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (2 * N + 1)
  have hnegOne : Upstream.finiteQPoch (-1) Q N ≠ 0 :=
    finiteQPoch_neg_one_ne_zero Q hQ N
  have hqPoch : Upstream.finiteQPoch q Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ N
  have hzeroN : Upstream.finiteQPoch (0 : ℂ) Q N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hzeroN1 : Upstream.finiteQPoch (0 : ℂ) Q (N + 1) ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have haqT : Tendsto (fun M => a M * Q) atTop (nhds Q) := by
    simpa using ha.mul_const Q
  have hbLowerT : Tendsto (fun M => -(a M * Q)) atTop (nhds (-Q)) := by
    simpa using (ha.mul_const Q).neg
  have hrecipLowerT : Tendsto (fun M => a M * Q * u M)
      atTop (nhds 0) := by
    simpa using (ha.mul_const Q).mul hu
  have hqLowerT : Tendsto (fun M => a M * q) atTop (nhds q) := by
    simpa using ha.mul_const q
  have hbalanceBCT : Tendsto (fun M => -(a M * Q * u M))
      atTop (nhds 0) := by
    simpa using ((ha.mul_const Q).mul hu).neg
  have hbalanceDET : Tendsto (fun M => a M * q * u M)
      atTop (nhds 0) := by
    simpa using (ha.mul_const q).mul hu
  have haqEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := 2 * N + 1) haqT hAQ
  have hrecipEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q 1 1 hQ0 one_ne_zero one_ne_zero N
  have hbLowerEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hbLowerT
      (finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ N)
  have hrecipLowerEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hrecipLowerT hzeroN
  have hqLowerEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hqLowerT hqPoch
  have hbalanceBCEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N + 1) hbalanceBCT hzeroN1
  have hbalanceDEEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N + 1) hbalanceDET hzeroN1
  have hC : q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero N (inv_ne_zero hQ0))
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hv hv0 Q (q * Q⁻¹ ^ N) 1 hQ0 hC one_ne_zero N
  filter_upwards [haqEvent, hrecipEvent, hbLowerEvent,
    hrecipLowerEvent, hqLowerEvent, hbalanceBCEvent,
    hbalanceDEEvent, htermEvent] with M haqM hrecipM hbLowerM
      hrecipLowerM hqLowerM hbalanceBCM hbalanceDEM htermM
  have hupperRecip : Upstream.finiteQPoch (1 / u M) Q N ≠ 0 := by
    simpa using hrecipM
  have hlowerB : Upstream.finiteQPoch
      (a M * Q / (-1)) Q N ≠ 0 := by
    convert hbLowerM using 2 <;> (try rfl) <;> ring
  have hlowerC : Upstream.finiteQPoch
      (a M * Q / (1 / u M)) Q N ≠ 0 := by
    have hparam : a M * Q / (1 / u M) = a M * Q * u M := by
      field_simp [hu0 M]
    rw [hparam]
    exact hrecipLowerM
  have hlowerD : Upstream.finiteQPoch
      (a M * Q / q) Q N ≠ 0 := by
    have hparam : a M * Q / q = a M * q := by
      dsimp [Q]
      field_simp [hq0]
    rw [hparam]
    exact hqLowerM
  have hbalanceBC : Upstream.finiteQPoch
      (a M * Q / ((-1) * (1 / u M))) Q (N + 1) ≠ 0 := by
    have hparam : a M * Q / ((-1) * (1 / u M)) =
        -(a M * Q * u M) := by
      field_simp [hu0 M]
    rw [hparam]
    exact hbalanceBCM
  have hbalanceDE : Upstream.finiteQPoch
      (a M * Q / (q * (1 / u M))) Q (N + 1) ≠ 0 := by
    have hparam : a M * Q / (q * (1 / u M)) = a M * q * u M := by
      dsimp [Q]
      field_simp [hq0, hu0 M]
    rw [hparam]
    exact hbalanceDEM
  have hterminating : Upstream.finiteQPoch
      (q * (1 / u M) * Q⁻¹ ^ N / a M) Q N ≠ 0 := by
    have hparam : q * (1 / u M) * Q⁻¹ ^ N / a M =
        (q * Q⁻¹ ^ N) / (1 * (a M * u M)) := by
      field_simp [ha0 M, hu0 M]
    rw [hparam]
    exact htermM
  have h1aM : 1 - a M ≠ 0 := by
    dsimp [a]
    simpa using neg_ne_zero.mpr (hu0 M)
  unfold SpecializedRegularAt
  refine
    { scalars := ⟨ha0 M, hQ0, by norm_num,
        div_ne_zero one_ne_zero (hu0 M), hq0,
        div_ne_zero one_ne_zero (hu0 M), h1aM⟩
      qN := hqN
      aq2N1 := haqM
      upperN := ⟨hnegOne, hupperRecip, hqPoch, hupperRecip⟩
      lowerN := ⟨hlowerB, hlowerC, hlowerD, hlowerC⟩
      balanceN1 := ⟨hbalanceBC, hbalanceDE⟩
      terminatingFourN := hterminating }

theorem extendedFiniteIdentity_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedEightSum q 1 0 N =
      extendedPrefactor q 1 0 N * extendedFourSum q 1 0 N := by
  let u : ℕ → ℂ := fun M => (q ^ 2) ^ (M + 1)
  obtain ⟨hu, hu0⟩ := canonicalTauPath_eventually hq0 hq
  have hreg := eventually_specializedRegularAt_canonical q hq0 hq N
  have ha0 : ∀ M, 1 + u M ≠ 0 := by
    intro M hzero
    have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
    have huNorm : ‖u M‖ < 1 := by
      dsimp [u]
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (q ^ 2)) hQ (by omega)
    have huEq : u M = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm huEq
    rw [norm_neg, norm_one] at hnorm
    linarith
  have hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ 1 + u M ≠ 0 ∧
        SpecializedRegularAt q (1 + u M) (u M) N := by
    filter_upwards [hreg] with M hM
    exact ⟨hu0 M, ha0 M, hM⟩
  exact extendedFiniteIdentity_endpoint_of_eventually_regular
    q hq0 hq N u hu hregular

end RNotes.PartII.Chapter04.Entry_4_2_7.Watson


