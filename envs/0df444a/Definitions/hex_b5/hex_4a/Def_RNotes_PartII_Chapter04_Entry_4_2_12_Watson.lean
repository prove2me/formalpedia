-- Prove2me | Definitions.hex_b5.hex_4a.Def_RNotes_PartII_Chapter04_Entry_4_2_12_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_12_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:49.242635+00:00
-- url     : https://prove2.me/theorems/b54ae301-4403-5369-81f8-7dbd36cd603b
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_12_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_12_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_12_Watson of the rnote repository at ff7e780a.

import Definitions.hex_0b.hex_32.Def_RNotes_PartII_Chapter04_Entry_4_2_8_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.12: finite Watson specialization

The source fixes Watson's distinguished parameter at `alpha = q`, pairs the
two square-root parameters, and sends the remaining two upper parameters to
infinity.  We reuse the homogeneous continuation from Entry 4.2.8, but take
the endpoint along the constant `alpha = q` path.  This keeps the terminating
identity inside its regular parameter domain before continuity removes the
two reciprocal parameters.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_12.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

namespace W8

open RNotes.PartII.Chapter04.Entry_4_2_8.Watson

end W8

noncomputable def extendedEightSum (q r t : ℂ) (N : ℕ) : ℂ :=
  RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightSum q r q t N

noncomputable def extendedFourSum (q r t : ℂ) (N : ℕ) : ℂ :=
  RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourSum q r q t N

noncomputable def extendedPrefactor (q t : ℂ) (N : ℕ) : ℂ :=
  RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedPrefactor q q t N

def SpecializedRegularAt (q r t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular q q r (-r) (1 / t) (1 / t) N

theorem root_norm_lt_one
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) : ‖r‖ < 1 :=
  RNotes.PartII.Chapter04.Entry_4_2_8.Watson.root_norm_lt_one q r hq hr

theorem one_sub_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : 1 - q ≠ 0 := by
  intro h
  have hq1 : q = 1 := sub_eq_zero.mp h |>.symm
  rw [hq1, norm_one] at hq
  linarith

theorem root_lower_parameters
    (q r : ℂ) (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    q * q / r = q * r ∧ q * q / (-r) = -(q * r) := by
  constructor
  · field_simp [hr0]
    rw [← hr]
    ring
  · rw [div_neg]
    field_simp [hr0]
    rw [← hr]
    ring

theorem extendedEightDenominator_endpoint_ne_zero
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) (N k : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightDenominator
      q r q 0 N k ≠ 0 := by
  have hrn := root_norm_lt_one q r hq hr
  have hqrn : ‖q * r‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg q, norm_nonneg r]
  have hqden := finiteEulerPochhammer_ne_zero q hq k
  have hroot := finiteQPoch_ne_zero_of_norm_lt_one (q * r) q hqrn hq k
  have hnroot := finiteQPoch_ne_zero_of_norm_lt_one (-(q * r)) q
    (by simpa using hqrn) hq k
  have hzero : Upstream.finiteQPoch (0 : ℂ) q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have htailNorm : ‖q ^ (N + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have htail := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ (N + 2)) q htailNorm hq k
  by_cases hq0 : q = 0
  · have hr0 : r = 0 := by
      exact eq_zero_of_pow_eq_zero (hr.trans hq0)
    subst q
    subst r
    simpa [RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightDenominator,
      Upstream.finiteQPoch] using hqden
  · have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
    obtain ⟨hqr, hqnr⟩ := root_lower_parameters q r hr hr0
    have htailEq : q * q ^ (N + 1) = q ^ (N + 2) := by
      rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]
      ring
    simpa [RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightDenominator,
      hqr, hqnr, htailEq] using
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hqden hroot) hnroot)
        (pow_ne_zero 2 hzero)) htail

theorem extendedFourDenominator_endpoint_ne_zero
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr : r ^ 2 = q) (N k : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourDenominator
      q r q 0 N k ≠ 0 := by
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have hrn := root_norm_lt_one q r hq hr
  have hqrn : ‖q * r‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg q, norm_nonneg r]
  have hqden : Upstream.finiteQPochhammer q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero q hq k
  have hroot := finiteQPoch_ne_zero_of_norm_lt_one (q * r) q hqrn hq k
  have hnroot := finiteQPoch_ne_zero_of_norm_lt_one (-(q * r)) q
    (by simpa using hqrn) hq k
  obtain ⟨hqr, hqnr⟩ := root_lower_parameters q r hr hr0
  have hC : q⁻¹ ^ N / q ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hq0
  have hdeform :
      scaledInverseParameterDeformation q (q⁻¹ ^ N / q) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)
  simpa [RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourDenominator,
    hqr, hqnr] using
    mul_ne_zero (mul_ne_zero (mul_ne_zero hqden hroot) hnroot) hdeform

theorem continuousAt_extendedEightSum_endpoint
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedEightSum q r t N) 0 := by
  unfold extendedEightSum
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightSum
  apply continuousAt_finset_sum
  intro k _hk
  have hden := extendedEightDenominator_endpoint_ne_zero q r hq hr N k
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightTerm
  fun_prop (disch := simpa
    [RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightDenominator]
      using hden)

theorem continuousAt_extendedFourSum_endpoint
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr : r ^ 2 = q) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourSum q r t N) 0 := by
  unfold extendedFourSum
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  have hden := extendedFourDenominator_endpoint_ne_zero q r hq0 hq hr N k
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourTerm
  fun_prop (disch := simpa
    [RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourDenominator]
      using hden)

theorem continuousAt_extendedPrefactor_endpoint (q : ℂ) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedPrefactor q t N) 0 := by
  unfold extendedPrefactor
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedPrefactor
  fun_prop (disch := simp [Upstream.finiteQPoch])

theorem extendedFiniteIdentity_endpoint_of_eventually_regular
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) (u : ℕ → ℂ) (hu : Tendsto u atTop (nhds 0))
    (hregular : ∀ᶠ M in atTop, u M ≠ 0 ∧ SpecializedRegularAt q r (u M) N) :
    extendedEightSum q r 0 N =
      extendedPrefactor q 0 N * extendedFourSum q r 0 N := by
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have heq : ∀ᶠ M in atTop,
      extendedEightSum q r (u M) N =
        extendedPrefactor q (u M) N * extendedFourSum q r (u M) N := by
    filter_upwards [hregular] with M hM
    exact RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFiniteIdentity_of_regular
      q r q (u M) N hr hr0 hq0 hM.1 (one_sub_ne_zero q hq) hM.2
  have hleft := (continuousAt_extendedEightSum_endpoint q r hq hr N).tendsto.comp hu
  have hpref := (continuousAt_extendedPrefactor_endpoint q N).tendsto.comp hu
  have hfour :=
    (continuousAt_extendedFourSum_endpoint q r hq0 hq hr N).tendsto.comp hu
  exact tendsto_nhds_unique hleft
    ((hpref.mul hfour).congr' (heq.mono fun _ h => h.symm))

theorem eventually_specializedRegularAt_canonical
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt q r (q ^ (M + 1)) N := by
  let u : ℕ → ℂ := fun M => q ^ (M + 1)
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have hrnorm := root_norm_lt_one q r hq hr
  have hqrnorm : ‖q * r‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg q, norm_nonneg r]
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hq0
  have hu2 : Tendsto (fun M => u M ^ 2) atTop (nhds 0) := by
    simpa using hu.pow 2
  have hu20 : ∀ M, u M ^ 2 ≠ 0 := fun M => pow_ne_zero 2 (hu0 M)
  have hqN : Upstream.finiteQPoch q q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq N
  have hq2norm : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2N : Upstream.finiteQPoch (q ^ 2) q (2 * N + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) q hq2norm hq (2 * N + 1)
  have hrN : Upstream.finiteQPoch r q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one r q hrnorm hq N
  have hnrN : Upstream.finiteQPoch (-r) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-r) q (by simpa) hq N
  have hqrN : Upstream.finiteQPoch (q * r) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q * r) q hqrnorm hq N
  have hnqrN : Upstream.finiteQPoch (-(q * r)) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-(q * r)) q (by
      rw [norm_neg]
      exact hqrnorm) hq N
  have hnegqN : Upstream.finiteQPoch (-q) q (N + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq (N + 1)
  have hzeroN : Upstream.finiteQPoch (0 : ℂ) q N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hzeroN1 : Upstream.finiteQPoch (0 : ℂ) q (N + 1) ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hrecipEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 q 1 1 hq0 one_ne_zero one_ne_zero N
  have hlowerInfT : Tendsto (fun M => q ^ 2 * u M) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hu
  have hlowerInfEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := N) hlowerInfT hzeroN
  have hbalanceInfT : Tendsto (fun M => q ^ 2 * u M ^ 2)
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hu2
  have hbalanceInfEvent := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := q) (k := N + 1) hbalanceInfT hzeroN1
  have hC : q⁻¹ ^ N / q ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hq0
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu2 hu20 q (q⁻¹ ^ N / q) 1 hq0 hC one_ne_zero N
  filter_upwards [hrecipEvent, hlowerInfEvent, hbalanceInfEvent, htermEvent]
    with M hrecipM hlowerInfM hbalanceInfM htermM
  have hupperInf : Upstream.finiteQPoch (1 / u M) q N ≠ 0 := by
    simpa using hrecipM
  have hlowerInf : Upstream.finiteQPoch (q * q / (1 / u M)) q N ≠ 0 := by
    have hp : q * q / (1 / u M) = q ^ 2 * u M := by
      field_simp [hu0 M]
    rw [hp]
    exact hlowerInfM
  obtain ⟨hqr, hqnr⟩ := root_lower_parameters q r hr hr0
  have hbalanceRoot :
      Upstream.finiteQPoch (q * q / (r * (-r))) q (N + 1) ≠ 0 := by
    have hp : q * q / (r * (-r)) = -q := by
      rw [← hr]
      field_simp [hr0]
    rw [hp]
    exact hnegqN
  have hbalanceInf :
      Upstream.finiteQPoch (q * q / ((1 / u M) * (1 / u M))) q
        (N + 1) ≠ 0 := by
    have hp : q * q / ((1 / u M) * (1 / u M)) = q ^ 2 * u M ^ 2 := by
      field_simp [hu0 M]
    rw [hp]
    exact hbalanceInfM
  have hterminating :
      Upstream.finiteQPoch
        ((1 / u M) * (1 / u M) * q⁻¹ ^ N / q) q N ≠ 0 := by
    have hp : (1 / u M) * (1 / u M) * q⁻¹ ^ N / q =
        (q⁻¹ ^ N / q) / (1 * u M ^ 2) := by
      field_simp [hu0 M, hq0]
    rw [hp]
    exact htermM
  unfold SpecializedRegularAt
  refine
    { scalars := ⟨hq0, hq0, hr0, neg_ne_zero.mpr hr0,
        div_ne_zero one_ne_zero (hu0 M),
        div_ne_zero one_ne_zero (hu0 M), one_sub_ne_zero q hq⟩
      qN := hqN
      aq2N1 := ?_
      upperN := ⟨hrN, hnrN, hupperInf, hupperInf⟩
      lowerN := ⟨?_, ?_, hlowerInf, hlowerInf⟩
      balanceN1 := ⟨hbalanceRoot, hbalanceInf⟩
      terminatingFourN := hterminating }
  · simpa [pow_two] using hq2N
  · rw [hqr]
    exact hqrN
  · rw [hqnr]
    exact hnqrN

theorem extendedFiniteIdentity_endpoint
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    extendedEightSum q r 0 N =
      extendedPrefactor q 0 N * extendedFourSum q r 0 N := by
  let u : ℕ → ℂ := fun M => q ^ (M + 1)
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hq0
  have hreg := eventually_specializedRegularAt_canonical q r hq0 hq hr N
  have hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ SpecializedRegularAt q r (u M) N := by
    filter_upwards [hreg] with M hM
    exact ⟨hu0 M, hM⟩
  exact extendedFiniteIdentity_endpoint_of_eventually_regular
    q r hq0 hq hr N u hu hregular

end RNotes.PartII.Chapter04.Entry_4_2_12.Watson


