-- Prove2me | Definitions.hex_0b.hex_32.Def_RNotes_PartII_Chapter04_Entry_4_2_8_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_8_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:38:55.996844+00:00
-- url     : https://prove2.me/theorems/0b324b00-39f4-58fd-9472-3b273f1d5d52
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_8_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_8_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_8_Watson of the rnote repository at 10f18208.

import Definitions.hex_ef.hex_68.Def_RNotes_PartII_Chapter04_Entry_4_2_7_Watson
import Definitions.hex_33.hex_b7.Def_RNotes_PartII_Chapter02_Entry_2_3_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 4.2.8: finite Watson specialization

The square-root parameters occur as an opposite pair.  The finite products
are retained as a pair until `r ^ 2 = q` removes the choice of root.  The two
parameters sent to infinity use one homogeneous coordinate; their quadratic
lower product is homogenized in `t ^ 2`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_8.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

noncomputable def extendedEightTerm
    (q r a t : ℂ) (N k : ℕ) : ℂ :=
  vwpContinuation a q k *
    ((Upstream.finiteQPoch r q k *
        Upstream.finiteQPoch (-r) q k *
        scaledInverseParameterDeformation q 1 t k ^ 2 *
        Upstream.finiteQPoch (q⁻¹ ^ N) q k) /
      (Upstream.finiteQPoch q q k *
        Upstream.finiteQPoch (a * q / r) q k *
        Upstream.finiteQPoch (a * q / (-r)) q k *
        Upstream.finiteQPoch (a * q * t) q k ^ 2 *
        Upstream.finiteQPoch (a * q ^ (N + 1)) q k)) *
    (-a ^ 2 * q ^ (N + 1)) ^ k

noncomputable def extendedEightSum
    (q r a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedEightTerm q r a t N k

noncomputable def extendedFourTerm
    (q r a t : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      scaledInverseParameterDeformation q 1 t k ^ 2 *
      Upstream.finiteQPoch (-a) q k) /
    (Upstream.finiteQPochhammer q k *
      Upstream.finiteQPoch (a * q / r) q k *
      Upstream.finiteQPoch (a * q / (-r)) q k *
      scaledInverseParameterDeformation q (q⁻¹ ^ N / a) (t ^ 2) k) *
    q ^ k

noncomputable def extendedFourSum
    (q r a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedFourTerm q r a t N k

noncomputable def extendedPrefactor
    (q a t : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q N *
      Upstream.finiteQPoch (a * q * t ^ 2) q N /
    (Upstream.finiteQPoch (a * q * t) q N ^ 2)

noncomputable def extendedEightDenominator
    (q r a t : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPoch q q k *
    Upstream.finiteQPoch (a * q / r) q k *
    Upstream.finiteQPoch (a * q / (-r)) q k *
    Upstream.finiteQPoch (a * q * t) q k ^ 2 *
    Upstream.finiteQPoch (a * q ^ (N + 1)) q k

noncomputable def extendedFourDenominator
    (q r a t : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPochhammer q k *
    Upstream.finiteQPoch (a * q / r) q k *
    Upstream.finiteQPoch (a * q / (-r)) q k *
    scaledInverseParameterDeformation q (q⁻¹ ^ N / a) (t ^ 2) k

noncomputable def extendedPrefactorDenominator
    (q a t : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q * t) q N ^ 2

theorem extendedEightTerm_eq_standard
    (q r a t : ℂ) (N k : ℕ) (hr : r ^ 2 = q)
    (hr0 : r ≠ 0) (ht : t ≠ 0) (h1a : 1 - a ≠ 0) :
    extendedEightTerm q r a t N k =
      watsonStandardEightPhiTerm
        a q r (-r) (1 / t) (1 / t) N k := by
  have hdeform := finitePoch_div_mul_pow_eq_scaledDeformation
    q 1 t ht k
  have hlower : a * q / (1 / t) = a * q * t := by
    field_simp [ht]
  have harg :
      a ^ 2 * q ^ (N + 2) / (r * (-r) * (1 / t) * (1 / t)) =
        (-a ^ 2 * q ^ (N + 1)) * t ^ 2 := by
    field_simp [hr0, ht]
    rw [hr]
    ring
  unfold extendedEightTerm watsonStandardEightPhiTerm
  rw [vwpContinuation_eq_standard a q h1a k, hlower, harg, mul_pow]
  rw [← hdeform]
  have hpow : (-a ^ 2 * q ^ (N + 1) * t ^ 2) ^ k =
      (-a ^ 2) ^ k * (q ^ (N + 1)) ^ k * (t ^ k * t ^ k) := by
    rw [mul_pow, mul_pow, show t ^ 2 = t * t by ring, mul_pow]
  rw [hpow]
  ring

theorem extendedFourTerm_eq_standard
    (q r a t : ℂ) (N k : ℕ) (hr : r ^ 2 = q)
    (hr0 : r ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) :
    extendedFourTerm q r a t N k =
      watsonStandardFourPhiTerm
        a q r (-r) (1 / t) (1 / t) N k := by
  have hupper : a * q / (r * (-r)) = -a := by
    rw [← hr]
    field_simp [hr0]
  have hlower : (1 / t) * (1 / t) * q⁻¹ ^ N / a =
      (q⁻¹ ^ N / a) / (t ^ 2) := by
    field_simp [ha, ht]
  have hnum := finitePoch_div_mul_pow_eq_scaledDeformation
    q 1 t ht k
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hden := finitePoch_div_mul_pow_eq_scaledDeformation
    q (q⁻¹ ^ N / a) (t ^ 2) ht2 k
  unfold watsonStandardFourPhiTerm extendedFourTerm
  rw [hupper, hlower]
  have htPow : (t ^ 2) ^ k = t ^ k * t ^ k := by
    rw [show t ^ 2 = t * t by ring, mul_pow]
  rw [← hnum, ← hden, htPow]
  field_simp [pow_ne_zero k ht]

theorem extendedPrefactor_eq_standard
    (q a t : ℂ) (N : ℕ) (ht : t ≠ 0) :
    extendedPrefactor q a t N =
      watsonStandardPrefactor a q (1 / t) (1 / t) N := by
  have hnum : a * q / ((1 / t) * (1 / t)) = a * q * t ^ 2 := by
    field_simp [ht]
  have hden : a * q / (1 / t) = a * q * t := by
    field_simp [ht]
  unfold extendedPrefactor watsonStandardPrefactor
  rw [hnum, hden]
  simp [pow_two]

theorem root_norm_lt_one
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) : ‖r‖ < 1 :=
  RNotes.PartII.Chapter02.Entry_2_3_2.root_norm_lt_one q r hq hr

theorem root_pair (q r : ℂ) (hr : r ^ 2 = q) (k : ℕ) :
    Upstream.finiteQPoch r q k * Upstream.finiteQPoch (-r) q k =
      Upstream.finiteQPoch q (q ^ 2) k :=
  RNotes.PartII.Chapter02.Entry_2_3_2.finite_root_pair q r hr k

theorem extendedEightDenominator_endpoint_ne_zero
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) (N k : ℕ) :
    extendedEightDenominator q r 1 0 N k ≠ 0 := by
  have hrn := root_norm_lt_one q r hq hr
  have hqden := finiteEulerPochhammer_ne_zero q hq k
  have hrden := finiteQPoch_ne_zero_of_norm_lt_one r q hrn hq k
  have hnrden := finiteQPoch_ne_zero_of_norm_lt_one (-r) q (by simpa) hq k
  have hzero : Upstream.finiteQPoch (0 : ℂ) q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have htailNorm : ‖q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have htail := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ (N + 1)) q htailNorm hq k
  have hqr : q / r = r := by
    by_cases hr0 : r = 0
    · subst r
      have hq0 : q = 0 := by simpa using hr.symm
      simp [hq0]
    · field_simp [hr0]
      simpa [pow_two] using hr.symm
  have hqnr : q / -r = -r := by rw [div_neg, hqr]
  have hproduct := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hqden hrden) hnrden)
      (pow_ne_zero 2 hzero)) htail
  simpa [extendedEightDenominator, hqr, hqnr] using hproduct

theorem extendedFourDenominator_endpoint_ne_zero
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr : r ^ 2 = q) (N k : ℕ) :
    extendedFourDenominator q r 1 0 N k ≠ 0 := by
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have hrn := root_norm_lt_one q r hq hr
  have hqden : Upstream.finiteQPochhammer q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero q hq k
  have hrden := finiteQPoch_ne_zero_of_norm_lt_one r q hrn hq k
  have hnrden := finiteQPoch_ne_zero_of_norm_lt_one (-r) q (by simpa) hq k
  have hqr : q / r = r := by
    field_simp [hr0]
    simpa [pow_two] using hr.symm
  have hqnr : q / -r = -r := by rw [div_neg, hqr]
  have hC : q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hq0)
  have hdeform :
      scaledInverseParameterDeformation q (q⁻¹ ^ N) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)
  have hproduct :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hqden hrden) hnrden) hdeform
  simpa [extendedFourDenominator, hqr, hqnr] using hproduct

theorem extendedPrefactorDenominator_endpoint_ne_zero
    (q : ℂ) (N : ℕ) :
    extendedPrefactorDenominator q 1 0 N ≠ 0 := by
  simp [extendedPrefactorDenominator, Upstream.finiteQPoch]

theorem continuousAt_extendedEightSum_endpointPath
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedEightSum q r (1 + t) t N) 0 := by
  unfold extendedEightSum
  apply continuousAt_finset_sum
  intro k _hk
  have hden := extendedEightDenominator_endpoint_ne_zero q r hq hr N k
  unfold extendedEightTerm
  fun_prop (disch := simpa [extendedEightDenominator] using hden)

theorem continuousAt_extendedFourSum_endpointPath
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr : r ^ 2 = q) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourSum q r (1 + t) t N) 0 := by
  unfold extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  have hden := extendedFourDenominator_endpoint_ne_zero q r hq0 hq hr N k
  unfold extendedFourTerm
  fun_prop (disch := simpa [extendedFourDenominator] using hden)

theorem continuousAt_extendedPrefactor_endpointPath
    (q : ℂ) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedPrefactor q (1 + t) t N) 0 := by
  have hden := extendedPrefactorDenominator_endpoint_ne_zero q N
  unfold extendedPrefactor
  fun_prop (disch := simpa [extendedPrefactorDenominator] using hden)

def SpecializedRegularAt
    (q r a t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular a q r (-r) (1 / t) (1 / t) N

theorem extendedFiniteIdentity_of_regular
    (q r a t : ℂ) (N : ℕ) (hr : r ^ 2 = q)
    (hr0 : r ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0)
    (h1a : 1 - a ≠ 0) (hreg : SpecializedRegularAt q r a t N) :
    extendedEightSum q r a t N =
      extendedPrefactor q a t N * extendedFourSum q r a t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    a q r (-r) (1 / t) (1 / t) N hreg
  calc
    extendedEightSum q r a t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm a q r (-r) (1 / t) (1 / t) N k := by
      apply Finset.sum_congr rfl
      intro k _hk
      exact extendedEightTerm_eq_standard q r a t N k hr hr0 ht h1a
    _ = watsonStandardPrefactor a q (1 / t) (1 / t) N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm a q r (-r) (1 / t) (1 / t) N k := hwatson
    _ = extendedPrefactor q a t N * extendedFourSum q r a t N := by
      rw [← extendedPrefactor_eq_standard q a t N ht]
      unfold extendedFourSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact (extendedFourTerm_eq_standard q r a t N k hr hr0 ha ht).symm

theorem extendedFiniteIdentity_endpoint_of_eventually_regular
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) (u : ℕ → ℂ) (hu : Tendsto u atTop (nhds 0))
    (hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ 1 + u M ≠ 0 ∧
        SpecializedRegularAt q r (1 + u M) (u M) N) :
    extendedEightSum q r 1 0 N =
      extendedPrefactor q 1 0 N * extendedFourSum q r 1 0 N := by
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have heq : ∀ᶠ M in atTop,
      extendedEightSum q r (1 + u M) (u M) N =
        extendedPrefactor q (1 + u M) (u M) N *
          extendedFourSum q r (1 + u M) (u M) N := by
    filter_upwards [hregular] with M hM
    have h1a : 1 - (1 + u M) ≠ 0 := by
      simpa using neg_ne_zero.mpr hM.1
    exact extendedFiniteIdentity_of_regular q r (1 + u M) (u M) N
      hr hr0 hM.2.1 hM.1 h1a hM.2.2
  have hleft :=
    (continuousAt_extendedEightSum_endpointPath q r hq hr N).tendsto.comp hu
  have hleft' : Tendsto
      (fun M => extendedEightSum q r (1 + u M) (u M) N)
      atTop (nhds (extendedEightSum q r 1 0 N)) := by
    first | exact hleft | (have hsimpa_aux := hleft; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hleft; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hleft
  have hpref :=
    (continuousAt_extendedPrefactor_endpointPath q N).tendsto.comp hu
  have hfour :=
    (continuousAt_extendedFourSum_endpointPath q r hq0 hq hr N).tendsto.comp hu
  have hright : Tendsto
      (fun M => extendedPrefactor q (1 + u M) (u M) N *
        extendedFourSum q r (1 + u M) (u M) N)
      atTop (nhds (extendedPrefactor q 1 0 N * extendedFourSum q r 1 0 N)) := by
    simpa using hpref.mul hfour
  exact tendsto_nhds_unique hleft'
    (hright.congr' (heq.mono fun _ h => h.symm))

theorem eventually_specializedRegularAt_canonical
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt q r
        (1 + q ^ (M + 1)) (q ^ (M + 1)) N := by
  let u : ℕ → ℂ := fun M => q ^ (M + 1)
  let a : ℕ → ℂ := fun M => 1 + u M
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have hrnorm := root_norm_lt_one q r hq hr
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hq0
  have huNorm : ∀ M, ‖u M‖ < 1 := by
    intro M
    dsimp [u]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have ha0 : ∀ M, a M ≠ 0 := by
    intro M hzero
    have huEq : u M = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm huEq
    rw [norm_neg, norm_one] at hnorm
    linarith [huNorm M]
  have ha : Tendsto a atTop (nhds 1) := by
    simpa [a] using tendsto_const_nhds.add hu
  have hu2 : Tendsto (fun M => u M ^ 2) atTop (nhds 0) := by
    simpa using hu.pow 2
  have hv : Tendsto (fun M => a M * u M ^ 2) atTop (nhds 0) := by
    simpa using ha.mul hu2
  have hv0 : ∀ M, a M * u M ^ 2 ≠ 0 :=
    fun M => mul_ne_zero (ha0 M) (pow_ne_zero 2 (hu0 M))
  have hqN : Upstream.finiteQPoch q q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq N
  have haqN : Upstream.finiteQPoch q q (2 * N + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq (2 * N + 1)
  have hrN : Upstream.finiteQPoch r q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one r q hrnorm hq N
  have hnrN : Upstream.finiteQPoch (-r) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-r) q (by simpa) hq N
  have hnegOne : Upstream.finiteQPoch (-1) q (N + 1) ≠ 0 :=
    finiteQPoch_neg_one_ne_zero q hq (N + 1)
  have hzeroN : Upstream.finiteQPoch (0 : ℂ) q N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hzeroN1 : Upstream.finiteQPoch (0 : ℂ) q (N + 1) ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hqr : q / r = r := by
    field_simp [hr0]
    simpa [pow_two] using hr.symm
  have hqnr : q / -r = -r := by rw [div_neg, hqr]
  have haqT : Tendsto (fun M => a M * q) atTop (nhds q) := by
    simpa using ha.mul_const q
  have hlowerRT : Tendsto (fun M => a M * q / r) atTop (nhds r) := by
    convert haqT.div_const r using 1 <;> (try rfl)
    simp [hqr]
  have hlowerNRT : Tendsto (fun M => a M * q / (-r)) atTop (nhds (-r)) := by
    convert haqT.div_const (-r) using 1 <;> (try rfl)
    simp [hqnr]
  have hlowerInfT : Tendsto (fun M => a M * q * u M) atTop (nhds 0) := by
    simpa using (ha.mul_const q).mul hu
  have hbalanceRT : Tendsto (fun M => -(a M)) atTop (nhds (-1)) := by
    simpa using ha.neg
  have hbalanceInfT : Tendsto (fun M => a M * q * u M ^ 2)
      atTop (nhds 0) := by
    simpa using (ha.mul_const q).mul hu2
  have haqEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := 2 * N + 1) haqT haqN
  have hrecipEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 q 1 1 hq0 one_ne_zero one_ne_zero N
  have hlowerREvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := N) hlowerRT hrN
  have hlowerNREvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := N) hlowerNRT hnrN
  have hlowerInfEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := N) hlowerInfT hzeroN
  have hbalanceREvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := N + 1) hbalanceRT hnegOne
  have hbalanceInfEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := N + 1) hbalanceInfT hzeroN1
  have hC : q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hq0)
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hv hv0 q (q⁻¹ ^ N) 1 hq0 hC one_ne_zero N
  filter_upwards [haqEvent, hrecipEvent, hlowerREvent,
    hlowerNREvent, hlowerInfEvent, hbalanceREvent,
    hbalanceInfEvent, htermEvent] with M haqM hrecipM hlowerRM
      hlowerNRM hlowerInfM hbalanceRM hbalanceInfM htermM
  have hupperInf : Upstream.finiteQPoch (1 / u M) q N ≠ 0 := by
    simpa using hrecipM
  have hlowerInf : Upstream.finiteQPoch
      (a M * q / (1 / u M)) q N ≠ 0 := by
    have hp : a M * q / (1 / u M) = a M * q * u M := by
      field_simp [hu0 M]
    rw [hp]
    exact hlowerInfM
  have hbalanceRoot : Upstream.finiteQPoch
      (a M * q / (r * (-r))) q (N + 1) ≠ 0 := by
    have hp : a M * q / (r * (-r)) = -(a M) := by
      rw [← hr]
      field_simp [hr0]
    rw [hp]
    exact hbalanceRM
  have hbalanceInf : Upstream.finiteQPoch
      (a M * q / ((1 / u M) * (1 / u M))) q (N + 1) ≠ 0 := by
    have hp : a M * q / ((1 / u M) * (1 / u M)) =
        a M * q * u M ^ 2 := by
      field_simp [hu0 M]
    rw [hp]
    exact hbalanceInfM
  have hterminating : Upstream.finiteQPoch
      ((1 / u M) * (1 / u M) * q⁻¹ ^ N / a M) q N ≠ 0 := by
    have hp : (1 / u M) * (1 / u M) * q⁻¹ ^ N / a M =
        (q⁻¹ ^ N) / (1 * (a M * u M ^ 2)) := by
      field_simp [ha0 M, hu0 M]
    rw [hp]
    exact htermM
  unfold SpecializedRegularAt
  refine
    { scalars := ⟨ha0 M, hq0, hr0, neg_ne_zero.mpr hr0,
        div_ne_zero one_ne_zero (hu0 M),
        div_ne_zero one_ne_zero (hu0 M), by
          have heq : 1 - a M = -u M := by simp [a]
          rw [heq]
          exact neg_ne_zero.mpr (hu0 M)⟩
      qN := hqN
      aq2N1 := haqM
      upperN := ⟨hrN, hnrN, hupperInf, hupperInf⟩
      lowerN := ⟨hlowerRM, hlowerNRM, hlowerInf, hlowerInf⟩
      balanceN1 := ⟨hbalanceRoot, hbalanceInf⟩
      terminatingFourN := hterminating }

theorem extendedFiniteIdentity_endpoint
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    extendedEightSum q r 1 0 N =
      extendedPrefactor q 1 0 N * extendedFourSum q r 1 0 N := by
  let u : ℕ → ℂ := fun M => q ^ (M + 1)
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hq0
  have ha0 : ∀ M, 1 + u M ≠ 0 := by
    intro M hzero
    have huEq : u M = -1 := eq_neg_of_add_eq_zero_right hzero
    have huNorm : ‖u M‖ < 1 := by
      dsimp [u]
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hnorm := congrArg norm huEq
    rw [norm_neg, norm_one] at hnorm
    linarith
  have hreg := eventually_specializedRegularAt_canonical q r hq0 hq hr N
  have hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ 1 + u M ≠ 0 ∧
        SpecializedRegularAt q r (1 + u M) (u M) N := by
    filter_upwards [hreg] with M hM
    exact ⟨hu0 M, ha0 M, hM⟩
  exact extendedFiniteIdentity_endpoint_of_eventually_regular
    q r hq0 hq hr N u hu hregular

end RNotes.PartII.Chapter04.Entry_4_2_8.Watson


