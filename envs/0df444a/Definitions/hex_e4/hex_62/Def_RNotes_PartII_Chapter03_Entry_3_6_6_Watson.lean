-- Prove2me | Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson
-- name    : RNotes_PartII_Chapter03_Entry_3_6_6_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:52:57.307778+00:00
-- url     : https://prove2.me/theorems/e4625f60-0afa-5dc3-9aee-1ec31fbab8b0
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_6_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_6_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 43 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_6_Watson of the rnote repository at 10f18208.

import Definitions.hex_9e.hex_e0.Def_RNotes_Foundation_VWPContinuation
import Definitions.hex_49.hex_29.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.6.6: the finite Watson certificate for (3.6.13)

Part I Entry 12.2.1 obtains the Lambert representation used in (3.6.13)
from Watson's terminating transformation.  The required specialization has
base `Q=q^2`, parameters `b=-a`, `c=-1`, `e=q`, and a reciprocal parameter
`d=1/t`.  The existing homogeneous Watson development removes the endpoint
`t=0`.  This file removes the remaining apparent singularity at `a=1` by
combining the very-well-poised quotient with `(a;Q)_k` before specialization.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_6.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open Filter Topology
open scoped BigOperators

theorem vwpContinuation_eq_standard
    (a Q : ℂ) (ha : 1 - a ≠ 0) (k : ℕ) :
    vwpContinuation a Q k =
      (1 - a * Q ^ (2 * k)) / (1 - a) *
        Upstream.finiteQPoch a Q k := by
  cases k with
  | zero =>
      simp [vwpContinuation]
      field_simp [ha]
  | succ n =>
      have hhead :
          Upstream.finiteQPoch a Q (n + 1) =
            (1 - a) * Upstream.finiteQPoch (a * Q) Q n := by
        calc
          Upstream.finiteQPoch a Q (n + 1) =
              Upstream.finiteQPoch a Q n * (1 - a * Q ^ n) := by
                rw [Upstream.finiteQPoch_succ]
          _ = (1 - a * Q ^ n) * Upstream.finiteQPoch a Q n := by ring
          _ = (1 - a) * Upstream.finiteQPoch (a * Q) Q n :=
            (finiteQPoch_parameter_shift a Q n).symm
      rw [vwpContinuation, hhead]
      field_simp [ha]

/-- A homogeneous `8phi7` coefficient with its sole `a=1` singularity
replaced by the polynomial continuation above. -/
noncomputable def extendedHomogeneousEightPhiTerm
    (a Q b c e t : ℂ) (N k : ℕ) : ℂ :=
  vwpContinuation a Q k *
    ((Upstream.finiteQPoch b Q k *
        Upstream.finiteQPoch c Q k *
        scaledInverseParameterDeformation Q 1 t k *
        Upstream.finiteQPoch e Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ N) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch (a * Q / b) Q k *
        Upstream.finiteQPoch (a * Q / c) Q k *
        Upstream.finiteQPoch (a * Q * t) Q k *
        Upstream.finiteQPoch (a * Q / e) Q k *
        Upstream.finiteQPoch (a * Q ^ (N + 1)) Q k)) *
    (a ^ 2 * Q ^ (N + 2) / (b * c * e)) ^ k

/-- The Entry 12.2.1 specialization of the continued coefficient. -/
noncomputable def extendedEightTerm
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  vwpContinuation a Q k *
    ((Upstream.finiteQPoch (-a) Q k *
        Upstream.finiteQPoch (-1) Q k *
        scaledInverseParameterDeformation Q 1 t k *
        Upstream.finiteQPoch q Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ N) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch (-Q) Q k *
        Upstream.finiteQPoch (-a * Q) Q k *
        Upstream.finiteQPoch (a * Q * t) Q k *
        Upstream.finiteQPoch (a * q) Q k *
        Upstream.finiteQPoch (a * Q ^ (N + 1)) Q k)) *
    (a * q ^ (2 * N + 3)) ^ k

noncomputable def extendedEightSum
    (q a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedEightTerm q a t N k

noncomputable def specializedFourTerm
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  watsonHomogeneousFourPhiTerm
    a (q ^ 2) (-a) (-1) q t N k

noncomputable def specializedFourSum
    (q a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), specializedFourTerm q a t N k

noncomputable def specializedPrefactor
    (q a t : ℂ) (N : ℕ) : ℂ :=
  watsonHomogeneousPrefactor a (q ^ 2) q t N

noncomputable def extendedEightDenominator
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch (-Q) Q k *
    Upstream.finiteQPoch (-a * Q) Q k *
    Upstream.finiteQPoch (a * Q * t) Q k *
    Upstream.finiteQPoch (a * q) Q k *
    Upstream.finiteQPoch (a * Q ^ (N + 1)) Q k

theorem norm_sq_lt_one (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem extendedEightDenominator_endpoint_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedEightDenominator q 1 0 N k ≠ 0 := by
  let Q := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hEuler := finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ k
  have hnegQ := finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q
    (by simpa) hQ k
  have hq := finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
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
          (mul_ne_zero hEuler hnegQ) hnegQ) hzero) hq) htail

theorem specializedFourDenominator_endpoint_ne_zero
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    watsonHomogeneousFourPhiDenominator
      1 (q ^ 2) (-1) (-1) q 0 N k ≠ 0 := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hEuler := finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ := finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q
    (by simpa) hQ k
  have hC : q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero N (inv_ne_zero hQ0))
  have hdeform :
      scaledInverseParameterDeformation Q (q * Q⁻¹ ^ N) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hQ0)
  unfold watsonHomogeneousFourPhiDenominator
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hEuler
  simp only [one_mul, div_neg, div_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hhammer hnegQ) hnegQ)
    hdeform

theorem specializedPrefactorDenominator_endpoint_ne_zero
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    watsonHomogeneousPrefactorDenominator
      1 (q ^ 2) q 0 N ≠ 0 := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hqPoch := finiteQPoch_ne_zero_of_norm_lt_one
    q (q ^ 2) hq hQ N
  have hzero : Upstream.finiteQPoch (0 : ℂ) (q ^ 2) N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hquot : q ^ 2 / q = q := by
    field_simp [hq0]
  unfold watsonHomogeneousPrefactorDenominator
  simpa [hquot] using mul_ne_zero hzero hqPoch

@[fun_prop] theorem continuous_qPoch_parameter
    (Q : ℂ) (k : ℕ) :
    Continuous (fun a : ℂ => RNotesQseries.qPoch a Q k) :=
  continuous_finiteQPoch_parameter Q k

@[fun_prop] theorem continuous_scaledInverseParameterDeformation_pair
    (Q : ℂ) (k : ℕ) :
    Continuous (fun p : ℂ × ℂ =>
      scaledInverseParameterDeformation Q p.1 p.2 k) := by
  unfold scaledInverseParameterDeformation
  fun_prop

theorem continuousAt_extendedEightTerm_endpointPath
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt
      (fun u : ℂ => extendedEightTerm q (1 + u) u N k) 0 := by
  have hden := extendedEightDenominator_endpoint_ne_zero q hq N k
  unfold extendedEightTerm
  dsimp only
  fun_prop (disch := simpa [extendedEightDenominator] using hden)

theorem continuousAt_specializedFourTerm_endpointPath
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt
      (fun u : ℂ => specializedFourTerm q (1 + u) u N k) 0 := by
  have hden := specializedFourDenominator_endpoint_ne_zero
    q hq0 hq N k
  unfold specializedFourTerm watsonHomogeneousFourPhiTerm
  fun_prop (disch := simpa [watsonHomogeneousFourPhiDenominator] using hden)

theorem continuousAt_specializedPrefactor_endpointPath
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun u : ℂ => specializedPrefactor q (1 + u) u N) 0 := by
  have hden := specializedPrefactorDenominator_endpoint_ne_zero
    q hq0 hq N
  unfold specializedPrefactor watsonHomogeneousPrefactor
  fun_prop (disch := simpa [watsonHomogeneousPrefactorDenominator] using hden)

theorem continuousAt_extendedEightSum_endpointPath
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun u : ℂ => extendedEightSum q (1 + u) u N) 0 := by
  unfold extendedEightSum
  apply continuousAt_finset_sum
  intro k hk
  exact continuousAt_extendedEightTerm_endpointPath q hq N k

theorem continuousAt_specializedFourSum_endpointPath
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun u : ℂ => specializedFourSum q (1 + u) u N) 0 := by
  unfold specializedFourSum
  apply continuousAt_finset_sum
  intro k hk
  exact continuousAt_specializedFourTerm_endpointPath q hq0 hq N k

theorem extendedHomogeneousEightPhiTerm_eq_homogeneous
    (a Q b c e t : ℂ) (N k : ℕ) (ha : 1 - a ≠ 0) :
    extendedHomogeneousEightPhiTerm a Q b c e t N k =
      watsonHomogeneousEightPhiTerm a Q b c e t N k := by
  rw [extendedHomogeneousEightPhiTerm, watsonHomogeneousEightPhiTerm,
    vwpContinuation_eq_standard a Q ha k]
  ring

theorem extendedEightTerm_eq_homogeneous
    (q a t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ha : a ≠ 0)
    (h1a : 1 - a ≠ 0) :
    extendedEightTerm q a t N k =
      watsonHomogeneousEightPhiTerm
        a (q ^ 2) (-a) (-1) q t N k := by
  rw [← extendedHomogeneousEightPhiTerm_eq_homogeneous
    a (q ^ 2) (-a) (-1) q t N k h1a]
  unfold extendedEightTerm extendedHomogeneousEightPhiTerm
  dsimp only
  have harg :
      a ^ 2 * (q ^ 2) ^ (N + 2) / ((-a) * (-1) * q) =
        a * q ^ (2 * N + 3) := by
    field_simp [ha, hq]
    ring
  rw [harg]
  have hb : a * q ^ 2 / -a = -(q ^ 2) := by
    field_simp [ha]
  have hc : a * q ^ 2 / (-1) = -(a * q ^ 2) := by ring
  have he : a * q ^ 2 / q = a * q := by
    field_simp [hq]
  rw [hb, hc, he, show -a * q ^ 2 = -(a * q ^ 2) by ring]

theorem extendedEightSum_eq_homogeneous
    (q a t : ℂ) (N : ℕ) (hq : q ≠ 0) (ha : a ≠ 0)
    (h1a : 1 - a ≠ 0) :
    extendedEightSum q a t N =
      ∑ k ∈ Finset.range (N + 1),
        watsonHomogeneousEightPhiTerm
          a (q ^ 2) (-a) (-1) q t N k := by
  apply Finset.sum_congr rfl
  intro k hk
  exact extendedEightTerm_eq_homogeneous q a t N k hq ha h1a

/-- Conventional Watson regularity for the one-point specialization before
the reciprocal and very-well-poised endpoints are taken. -/
def SpecializedRegularAt
    (q a t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular
    a (q ^ 2) (-a) (-1) (1 / t) q N

theorem extendedFiniteIdentity_of_regular
    (q a t : ℂ) (N : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0)
    (h1a : 1 - a ≠ 0)
    (hreg : SpecializedRegularAt q a t N) :
    extendedEightSum q a t N =
      specializedPrefactor q a t N *
        specializedFourSum q a t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    a (q ^ 2) (-a) (-1) (1 / t) q N hreg
  calc
    extendedEightSum q a t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonHomogeneousEightPhiTerm
            a (q ^ 2) (-a) (-1) q t N k :=
      extendedEightSum_eq_homogeneous q a t N hq ha h1a
    _ = ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            a (q ^ 2) (-a) (-1) (1 / t) q N k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (watsonStandardEightPhiTerm_eq_homogeneous
        a (q ^ 2) (-a) (-1) q t N k
        (neg_ne_zero.mpr ha) (by norm_num) hq ht).symm
    _ = watsonStandardPrefactor
          a (q ^ 2) (1 / t) q N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            a (q ^ 2) (-a) (-1) (1 / t) q N k := hwatson
    _ = specializedPrefactor q a t N *
        specializedFourSum q a t N := by
      rw [watsonStandardPrefactor_eq_homogeneous
        a (q ^ 2) q t N hq ht]
      unfold specializedPrefactor specializedFourSum specializedFourTerm
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact watsonStandardFourPhiTerm_eq_homogeneous
        a (q ^ 2) (-a) (-1) q t N k ha ht

theorem extendedFiniteIdentity_endpoint_of_eventually_regular
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ)
    (u : ℕ → ℂ) (hu : Tendsto u atTop (nhds 0))
    (hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ 1 + u M ≠ 0 ∧
        SpecializedRegularAt q (1 + u M) (u M) N) :
    extendedEightSum q 1 0 N =
      specializedPrefactor q 1 0 N *
        specializedFourSum q 1 0 N := by
  have heq : ∀ᶠ M in atTop,
      extendedEightSum q (1 + u M) (u M) N =
        specializedPrefactor q (1 + u M) (u M) N *
          specializedFourSum q (1 + u M) (u M) N := by
    filter_upwards [hregular] with M hM
    have h1a : 1 - (1 + u M) ≠ 0 := by
      simpa using neg_ne_zero.mpr hM.1
    exact extendedFiniteIdentity_of_regular
      q (1 + u M) (u M) N hq0 hM.2.1 hM.1 h1a hM.2.2
  have hleft :=
    (continuousAt_extendedEightSum_endpointPath q hq N).tendsto.comp hu
  have hpref :=
    (continuousAt_specializedPrefactor_endpointPath q hq0 hq N).tendsto.comp hu
  have hfour :=
    (continuousAt_specializedFourSum_endpointPath q hq0 hq N).tendsto.comp hu
  have hleft' : Tendsto
      (fun M => extendedEightSum q (1 + u M) (u M) N)
      atTop (nhds (extendedEightSum q 1 0 N)) := by
    first | exact hleft | (have hsimpa_aux := hleft; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hleft; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hleft
  have hright' : Tendsto
      (fun M => specializedPrefactor q (1 + u M) (u M) N *
        specializedFourSum q (1 + u M) (u M) N)
      atTop (nhds (specializedPrefactor q 1 0 N *
        specializedFourSum q 1 0 N)) := by
    simpa using hpref.mul hfour
  exact tendsto_nhds_unique hleft'
    (hright'.congr' (heq.mono fun _ h => h.symm))

theorem eventually_finiteQPoch_ne_zero_of_tendsto
    {x : ℕ → ℂ} {x0 Q : ℂ} {k : ℕ}
    (hx : Tendsto x atTop (nhds x0))
    (h0 : Upstream.finiteQPoch x0 Q k ≠ 0) :
    ∀ᶠ M in atTop, Upstream.finiteQPoch (x M) Q k ≠ 0 := by
  exact ((continuous_finiteQPoch_parameter Q k).continuousAt.tendsto.comp hx)
    |>.eventually_ne h0

theorem finiteQPoch_neg_one_ne_zero
    (Q : ℂ) (hQ : ‖Q‖ < 1) (k : ℕ) :
    Upstream.finiteQPoch (-1) Q k ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro j
  rw [qPochhammerFactor]
  cases j with
  | zero => norm_num
  | succ j =>
      simp only [neg_mul, one_mul, sub_neg_eq_add]
      intro hzero
      have hpow : Q ^ (j + 1) = -1 := by
        exact eq_neg_of_add_eq_zero_right hzero
      have hnorm := congrArg norm hpow
      rw [norm_pow, norm_neg, norm_one] at hnorm
      have hlt : ‖Q‖ ^ (j + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
      linarith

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
  have hv0 : ∀ M, a M * u M ≠ 0 := fun M => mul_ne_zero (ha0 M) (hu0 M)
  have hqN : Upstream.finiteQPoch Q Q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ N
  have hAQ : Upstream.finiteQPoch Q Q (2 * N + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (2 * N + 1)
  have hnegOne : Upstream.finiteQPoch (-1) Q N ≠ 0 :=
    finiteQPoch_neg_one_ne_zero Q hQ N
  have hnegQ : Upstream.finiteQPoch (-Q) Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ N
  have hqPoch : Upstream.finiteQPoch q Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ N
  have hzeroN : Upstream.finiteQPoch (0 : ℂ) Q N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hzeroN1 : Upstream.finiteQPoch (0 : ℂ) Q (N + 1) ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have haqT : Tendsto (fun M => a M * Q) atTop (nhds Q) := by
    simpa using ha.mul_const Q
  have hbT : Tendsto (fun M => -(a M)) atTop (nhds (-1)) := by
    simpa using ha.neg
  have hcLowerT : Tendsto (fun M => -(a M * Q)) atTop (nhds (-Q)) := by
    simpa using (ha.mul_const Q).neg
  have hdLowerT : Tendsto (fun M => a M * Q * u M) atTop (nhds 0) := by
    simpa using (ha.mul_const Q).mul hu
  have heLowerT : Tendsto (fun M => a M * q) atTop (nhds q) := by
    simpa using ha.mul_const q
  have hbalanceDET : Tendsto (fun M => a M * q * u M)
      atTop (nhds 0) := by
    simpa using (ha.mul_const q).mul hu
  have haqEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := 2 * N + 1) haqT hAQ
  have hbEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hbT hnegOne
  have hdEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q 1 1 hQ0 one_ne_zero one_ne_zero N
  have hcLowerEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hcLowerT hnegQ
  have hdLowerEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hdLowerT hzeroN
  have heLowerEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) heLowerT hqPoch
  have hbalanceDEEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N + 1) hbalanceDET hzeroN1
  have hC : q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero N (inv_ne_zero hQ0))
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hv hv0 Q (q * Q⁻¹ ^ N) 1 hQ0 hC one_ne_zero N
  filter_upwards [haqEvent, hbEvent, hdEvent, hcLowerEvent,
    hdLowerEvent, heLowerEvent, hbalanceDEEvent, htermEvent] with
    M haqM hbM hdM hcLowerM hdLowerM heLowerM hbalanceDEM htermM
  have hupperD : Upstream.finiteQPoch (1 / u M) Q N ≠ 0 := by
    simpa using hdM
  have hlowerB : Upstream.finiteQPoch
      (a M * Q / (-a M)) Q N ≠ 0 := by
    have hparam : a M * Q / (-a M) = -Q := by
      field_simp [ha0 M]
    rw [hparam]
    exact hnegQ
  have hlowerC : Upstream.finiteQPoch
      (a M * Q / (-1)) Q N ≠ 0 := by
    convert hcLowerM using 2 <;> (try rfl) <;> ring
  have hlowerD : Upstream.finiteQPoch
      (a M * Q / (1 / u M)) Q N ≠ 0 := by
    have hparam : a M * Q / (1 / u M) = a M * Q * u M := by
      field_simp [hu0 M]
    rw [hparam]
    exact hdLowerM
  have hlowerE : Upstream.finiteQPoch
      (a M * Q / q) Q N ≠ 0 := by
    have hparam : a M * Q / q = a M * q := by
      dsimp [Q]
      field_simp [hq0]
    rw [hparam]
    exact heLowerM
  have hbalanceBC : Upstream.finiteQPoch
      (a M * Q / ((-a M) * (-1))) Q (N + 1) ≠ 0 := by
    have hparam : a M * Q / ((-a M) * (-1)) = Q := by
      field_simp [ha0 M]
    rw [hparam]
    exact finiteEulerPochhammer_ne_zero Q hQ (N + 1)
  have hbalanceDE : Upstream.finiteQPoch
      (a M * Q / ((1 / u M) * q)) Q (N + 1) ≠ 0 := by
    have hparam : a M * Q / ((1 / u M) * q) = a M * q * u M := by
      dsimp [Q]
      field_simp [hq0, hu0 M]
    rw [hparam]
    exact hbalanceDEM
  have hterminating : Upstream.finiteQPoch
      ((1 / u M) * q * Q⁻¹ ^ N / a M) Q N ≠ 0 := by
    have hparam :
        (1 / u M) * q * Q⁻¹ ^ N / a M =
          (q * Q⁻¹ ^ N) / (1 * (a M * u M)) := by
      field_simp [ha0 M, hu0 M]
    rw [hparam]
    exact htermM
  have h1aM : 1 - a M ≠ 0 := by
    dsimp [a]
    simpa using neg_ne_zero.mpr (hu0 M)
  unfold SpecializedRegularAt
  refine
    { scalars := ⟨ha0 M, hQ0, neg_ne_zero.mpr (ha0 M), by norm_num,
        div_ne_zero one_ne_zero (hu0 M), hq0, h1aM⟩
      qN := hqN
      aq2N1 := haqM
      upperN := ⟨hbM, hnegOne, hupperD, hqPoch⟩
      lowerN := ⟨hlowerB, hlowerC, hlowerD, hlowerE⟩
      balanceN1 := ⟨hbalanceBC, hbalanceDE⟩
      terminatingFourN := hterminating }

theorem extendedFiniteIdentity_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedEightSum q 1 0 N =
      specializedPrefactor q 1 0 N *
        specializedFourSum q 1 0 N := by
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

noncomputable def endpointFourTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ N) (q ^ 2) k *
      Upstream.finiteQPoch q (q ^ 2) k /
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k ^ 2 *
    q ^ ((2 * N + 1) * k)

noncomputable def finiteMockTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k)) *
    ((-1 : ℂ) ^ k * Upstream.finiteQPoch q (q ^ 2) k *
      q ^ (k ^ 2) /
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k ^ 2)

theorem specializedFourTerm_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    specializedFourTerm q 1 0 N k = endpointFourTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hC : q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero N (inv_ne_zero hQ0))
  have htri : Q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hQ0
  unfold specializedFourTerm watsonHomogeneousFourPhiTerm endpointFourTerm
  rw [scaledInverseParameterDeformation_at_zero,
    scaledInverseParameterDeformation_at_zero]
  simp only [one_mul, div_neg, div_one]
  have hpower :
      (-1 : ℂ) ^ k * Q ^ k =
        (-(q * Q⁻¹ ^ N)) ^ k * q ^ ((2 * N + 1) * k) := by
    have hneg : -(q * Q⁻¹ ^ N) = (-1 : ℂ) * (q * Q⁻¹ ^ N) := by ring
    have hqexp :
        q ^ ((2 * N + 1) * k) = q ^ k * Q ^ (N * k) := by
      calc
        q ^ ((2 * N + 1) * k) = q ^ (k + 2 * (N * k)) := by
          congr 1
          ring
        _ = q ^ k * q ^ (2 * (N * k)) := by rw [pow_add]
        _ = q ^ k * Q ^ (N * k) := by
          rw [show q ^ (2 * (N * k)) = (q ^ 2) ^ (N * k) by
            rw [← pow_mul]]
    have hcancel : (Q⁻¹ ^ N) ^ k * Q ^ (N * k) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hQ0, one_pow]
    rw [hneg, mul_pow, mul_pow, hqexp]
    symm
    calc
      (-1 : ℂ) ^ k * (q ^ k * (Q⁻¹ ^ N) ^ k) *
          (q ^ k * Q ^ (N * k)) =
          (-1 : ℂ) ^ k * Q ^ k *
            ((Q⁻¹ ^ N) ^ k * Q ^ (N * k)) := by
        dsimp [Q]
        ring
      _ = (-1 : ℂ) ^ k * Q ^ k := by rw [hcancel, mul_one]
  have hratio :
      (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
          ((-(q * Q⁻¹ ^ N)) ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
        q ^ ((2 * N + 1) * k) := by
    have hnegC : (-(q * Q⁻¹ ^ N)) ^ k ≠ 0 :=
      pow_ne_zero k (neg_ne_zero.mpr hC)
    calc
      _ = (((-1 : ℂ) ^ k * Q ^ k) /
          (-(q * Q⁻¹ ^ N)) ^ k) := by
        field_simp [htri, hnegC]
      _ = _ := (div_eq_iff hnegC).2 (by
        simpa [mul_comm] using hpower)
  have hbc : Q / ((-1 : ℂ) * (-1)) = Q := by ring
  have hQhammerEq :
      Upstream.finiteQPoch Q Q k = Upstream.finiteQPochhammer Q k :=
    by simpa only using
      (RNotesQseries.qPoch_q_eq_qPochhammer Q k)
  rw [hbc, hQhammerEq]
  have halg (P A H D S T X : ℂ)
      (hH : H ≠ 0) (hD : D ≠ 0) (hT : T ≠ 0) :
      P * S * A * H / (H * D * D * T) * X =
        (P * A / D ^ 2) * (S / T * X) := by
    field_simp [hH, hD, hT]
  have hT :
      (-(q * Q⁻¹ ^ N)) ^ k * Q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC)) htri
  calc
    _ = (Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
            Upstream.finiteQPoch q Q k /
            Upstream.finiteQPoch (-Q) Q k ^ 2) *
          (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
            ((-(q * Q⁻¹ ^ N)) ^ k * Q ^ Nat.choose k 2) * Q ^ k) := by
      exact halg _ _ _ _ _ _ _ hhammer hnegQ hT
    _ = _ := by rw [hratio]

theorem endpointFourTerm_eq_finiteMockTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm q N k = finiteMockTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hNmK : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have hden : Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    mul_ne_zero hQNk hNmK
  have hterm := terminatingParameter_cleared Q hQ0 N k hk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hexponent :
      Q ^ Nat.choose k 2 * q ^ ((2 * N + 1) * k) /
          Q ^ (N * k) = q ^ (k ^ 2) := by
    have hsplit :
        q ^ ((2 * N + 1) * k) = q ^ k * Q ^ (N * k) := by
      calc
        q ^ ((2 * N + 1) * k) = q ^ (k + 2 * (N * k)) := by
          congr 1
          ring
        _ = q ^ k * q ^ (2 * (N * k)) := by rw [pow_add]
        _ = q ^ k * Q ^ (N * k) := by
          rw [show q ^ (2 * (N * k)) = (q ^ 2) ^ (N * k) by
            rw [← pow_mul]]
    have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
      RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    have htriangular : Q ^ Nat.choose k 2 * q ^ k = q ^ (k ^ 2) := by
      dsimp [Q]
      rw [show (q ^ 2) ^ Nat.choose k 2 =
          q ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
      rw [← pow_add, hchoose]
    rw [hsplit]
    calc
      Q ^ Nat.choose k 2 * (q ^ k * Q ^ (N * k)) / Q ^ (N * k) =
          Q ^ Nat.choose k 2 * q ^ k := by field_simp [hQNk]
      _ = q ^ (k ^ 2) := htriangular
  unfold endpointFourTerm finiteMockTerm
  rw [hsolve]
  have hneg : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hqPoch : Upstream.finiteQPoch q Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
  calc
    _ = (Upstream.finiteQPoch Q Q N /
          Upstream.finiteQPoch Q Q (N - k)) *
        ((-1 : ℂ) ^ k * Upstream.finiteQPoch q Q k *
          (Q ^ Nat.choose k 2 * q ^ ((2 * N + 1) * k) /
            Q ^ (N * k)) /
          Upstream.finiteQPoch (-Q) Q k ^ 2) := by
      dsimp only [Q] at hQNk hNmK hneg hqPoch ⊢
      field_simp [hQNk, hNmK, hneg, hqPoch]
    _ = _ := by rw [hexponent]

theorem specializedPrefactor_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (N : ℕ) :
    specializedPrefactor q 1 0 N =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch q (q ^ 2) N := by
  have hquot : q ^ 2 / q = q := by
    field_simp [hq0]
  unfold specializedPrefactor watsonHomogeneousPrefactor
  simp [Upstream.finiteQPoch, hquot]

theorem finitePoch_neg_one_succ
    (Q : ℂ) (k : ℕ) :
    Upstream.finiteQPoch (-1) Q (k + 1) =
      2 * Upstream.finiteQPoch (-Q) Q k := by
  rw [show k + 1 = 1 + k by omega, finiteQPoch_add]
  have hhead : Upstream.finiteQPoch (-1) Q 1 = 2 := by
    rw [Upstream.finiteQPoch_succ]
    norm_num [Upstream.finiteQPoch]
  rw [hhead, show (-1 : ℂ) * Q ^ 1 = -Q by rw [pow_one]; ring]

noncomputable def endpointEightPositiveTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  4 * ((-1 : ℂ) ^ k *
      Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ N) (q ^ 2) k *
      (q ^ 2) ^ Nat.choose k 2 * q ^ ((2 * N + 3) * k) /
    ((1 + (q ^ 2) ^ k) *
      Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) k))

noncomputable def finiteLambertTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N ^ 2 /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + k))) *
    q ^ (2 * k ^ 2 + k) / (1 + (q ^ 2) ^ k)

theorem endpointEightPositiveTerm_eq_finiteLambertTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk0 : 0 < k) (hkN : k ≤ N) :
    endpointEightPositiveTerm q N k = 4 * finiteLambertTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hPN : Upstream.finiteQPoch Q Q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ N
  have hPNmk : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hPNpk : Upstream.finiteQPoch Q Q (N + k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N + k)
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have htailNorm : ‖Q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail : Upstream.finiteQPoch (Q ^ (N + 1)) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q htailNorm hQ k
  have hplus : 1 + Q ^ k ≠ 0 := by
    intro hzero
    have hpow : Q ^ k = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm hpow
    rw [norm_pow, norm_neg, norm_one] at hnorm
    have hlt := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.ne_of_gt hk0)
    linarith
  have hterm := terminatingParameter_cleared Q hQ0 N k hkN
  have hden : Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    mul_ne_zero hQNk hPNmk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have htailEq :
      Upstream.finiteQPoch (Q ^ (N + 1)) Q k =
        Upstream.finiteQPoch Q Q (N + k) /
          Upstream.finiteQPoch Q Q N := by
    apply (eq_div_iff hPN).2
    have hadd := finiteQPoch_add Q Q N k
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hadd.symm
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hsplit :
      q ^ ((2 * N + 3) * k) = Q ^ (N * k) * q ^ (3 * k) := by
    calc
      q ^ ((2 * N + 3) * k) = q ^ (2 * (N * k) + 3 * k) := by
        congr 1
        ring
      _ = q ^ (2 * (N * k)) * q ^ (3 * k) := by rw [pow_add]
      _ = Q ^ (N * k) * q ^ (3 * k) := by
        rw [show q ^ (2 * (N * k)) = (q ^ 2) ^ (N * k) by
          rw [← pow_mul]]
  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  have hexponent :
      Q ^ Nat.choose k 2 * Q ^ Nat.choose k 2 *
          q ^ ((2 * N + 3) * k) / Q ^ (N * k) =
        q ^ (2 * k ^ 2 + k) := by
    rw [hsplit]
    calc
      Q ^ Nat.choose k 2 * Q ^ Nat.choose k 2 *
          (Q ^ (N * k) * q ^ (3 * k)) / Q ^ (N * k) =
          Q ^ Nat.choose k 2 * Q ^ Nat.choose k 2 * q ^ (3 * k) := by
        field_simp [hQNk]
      _ = q ^ (2 * k ^ 2 + k) := by
        dsimp [Q]
        rw [show (q ^ 2) ^ Nat.choose k 2 =
            q ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  unfold endpointEightPositiveTerm finiteLambertTerm
  rw [hsolve, htailEq]
  dsimp only [Q] at hPN hPNmk hPNpk hQNk htail hplus hexponent ⊢
  field_simp [hPN, hPNmk, hPNpk, hQNk, htail, hplus]
  have hclear := (div_eq_iff hQNk).mp hexponent
  simpa [pow_two, hsign, mul_assoc, mul_left_comm, mul_comm] using hclear

@[simp] theorem extendedEightTerm_endpoint_zero
    (q : ℂ) (N : ℕ) :
    extendedEightTerm q 1 0 N 0 = 1 := by
  simp [extendedEightTerm, vwpContinuation,
    scaledInverseParameterDeformation, Upstream.finiteQPoch]

theorem extendedEightTerm_endpoint_succ_eq
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedEightTerm q 1 0 N (k + 1) =
      endpointEightPositiveTerm q N (k + 1) := by
  let Q : ℂ := q ^ 2
  let m : ℕ := k + 1
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hQpoch : Upstream.finiteQPoch Q Q m ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ m
  have hQprev : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ : Upstream.finiteQPoch (-Q) Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ m
  have hnegQprev : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hqPoch : Upstream.finiteQPoch q Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ m
  have htailNorm : ‖Q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail : Upstream.finiteQPoch (Q ^ (N + 1)) Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q htailNorm hQ m
  have hm : 0 < m := by
    dsimp [m]
    omega
  have hplus : 1 + Q ^ m ≠ 0 := by
    intro hzero
    have hpow : Q ^ m = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm hpow
    rw [norm_pow, norm_neg, norm_one] at hnorm
    have hlt := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.ne_of_gt hm)
    linarith
  have hminus : 1 - Q ^ m ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hlt := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.ne_of_gt hm)
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_one] at hnorm
    linarith
  have hQsucc : Upstream.finiteQPoch Q Q m =
      Upstream.finiteQPoch Q Q k * (1 - Q ^ m) := by
    dsimp [m]
    rw [pow_succ]
    ring
  have hnegQsucc : Upstream.finiteQPoch (-Q) Q m =
      Upstream.finiteQPoch (-Q) Q k * (1 + Q ^ m) := by
    dsimp [m]
    rw [pow_succ]
    ring
  have hzeroPoch : Upstream.finiteQPoch (0 : ℂ) Q m = 1 := by
    simp [Upstream.finiteQPoch]
  unfold extendedEightTerm endpointEightPositiveTerm
  dsimp only [Q, m]
  rw [scaledInverseParameterDeformation_at_zero,
    finitePoch_neg_one_succ]
  simp only [one_mul, neg_one_mul, mul_zero]
  rw [hQsucc, hnegQsucc]
  simp only [vwpContinuation]
  simp only [one_mul, neg_one_mul, mul_zero]
  have hfactor : 1 - Q ^ (2 * m) =
      (1 - Q ^ m) * (1 + Q ^ m) := by
    rw [show 2 * m = m * 2 by omega, pow_mul]
    ring
  have hfactor' : 1 - (q ^ 2) ^ (2 * (k + 1)) =
      (1 - (q ^ 2) ^ (k + 1)) * (1 + (q ^ 2) ^ (k + 1)) := by
    simpa only [Q, m] using hfactor
  rw [hfactor']
  rw [show Upstream.finiteQPoch (0 : ℂ) (q ^ 2) (k + 1) = 1 by
    simpa only [Q, m] using hzeroPoch]
  rw [← pow_mul]
  have halg (A B C D E F G xm xp : ℂ)
      (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
      (hF : F ≠ 0) (hxm : xm ≠ 0) (hxp : xp ≠ 0) :
      (xm * xp * A) *
          ((2 * B * (2 * B) * C * D * E) /
            ((A * xm) * (B * xp) * (B * xp) * D * F)) * G =
        4 * (C * E * G / (xp * F)) := by
    field_simp [hA, hB, hD, hF, hxm, hxp]
    ring
  convert halg (Upstream.finiteQPoch Q Q k)
      (Upstream.finiteQPoch (-Q) Q k)
      ((-1 : ℂ) ^ m * Q ^ Nat.choose m 2)
      (Upstream.finiteQPoch q Q m)
      (Upstream.finiteQPoch (Q⁻¹ ^ N) Q m)
      (Upstream.finiteQPoch (Q ^ (N + 1)) Q m)
      (q ^ ((2 * N + 3) * m))
      (1 - Q ^ m) (1 + Q ^ m)
      hQprev hnegQprev hqPoch htail hminus hplus using 1 <;>
    dsimp [Q, m] <;> ring

theorem extendedEightSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedEightSum q 1 0 N =
      1 + 4 * (∑ k ∈ Finset.range N, finiteLambertTerm q N (k + 1)) := by
  unfold extendedEightSum
  rw [Finset.sum_range_succ']
  simp only [extendedEightTerm_endpoint_zero]
  rw [add_comm _ 1]
  rw [add_right_inj]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k + 1 ≤ N := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hk)
  rw [extendedEightTerm_endpoint_succ_eq q hq,
    endpointEightPositiveTerm_eq_finiteLambertTerm q hq0 hq N (k + 1)
      (by omega) hkN]

theorem specializedFourSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    specializedFourSum q 1 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteMockTerm q N k := by
  unfold specializedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [specializedFourTerm_endpoint_eq q hq0 hq,
    endpointFourTerm_eq_finiteMockTerm q hq0 hq N k hkN]

theorem finiteWatsonEndpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    1 + 4 * (∑ k ∈ Finset.range N, finiteLambertTerm q N (k + 1)) =
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch q (q ^ 2) N) *
        (∑ k ∈ Finset.range (N + 1), finiteMockTerm q N k) := by
  rw [← extendedEightSum_endpoint_eq q hq0 hq,
    ← specializedFourSum_endpoint_eq q hq0 hq,
    ← specializedPrefactor_endpoint_eq q hq0]
  exact extendedFiniteIdentity_endpoint q hq0 hq N

end RNotes.PartII.Chapter03.Entry_3_6_6.Watson


