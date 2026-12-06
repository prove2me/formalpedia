-- Prove2me | Definitions.hex_41.hex_4f.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Finite
-- name    : RNotes_PartII_Chapter04_Entry_4_2_3_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:22:04.610673+00:00
-- url     : https://prove2.me/theorems/414f5d2c-d097-5f41-a853-57f26a3e4e53
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_3_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_3_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_3_Finite of the rnote repository at 10f18208.

import Definitions.hex_c3.hex_2d.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Limit
import Definitions.hex_49.hex_29.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.3: the finite Watson specialization

Both auxiliary Watson parameters tend to infinity.  A single polynomial
coordinate `u` sends them along the diagonal path `1/u`, while the reciprocal
source parameters are homogenized in `b` and `c` before the endpoint is
taken.  This keeps the finite algebra meaningful at `b=0` and `c=0`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_3

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open Filter Topology

noncomputable section

noncomputable def auxiliaryEightTerm
    (A b c q u : ℂ) (N n : ℕ) : ℂ :=
  (1 - A * q ^ (2 * n)) / (1 - A) *
    ((Upstream.finiteQPoch A q n * homogeneousPoch A b q n *
        homogeneousPoch A c q n *
        scaledInverseParameterDeformation q 1 u n *
        scaledInverseParameterDeformation q 1 u n *
        Upstream.finiteQPoch (q⁻¹ ^ N) q n) /
      (Upstream.finiteQPoch q q n *
        Upstream.finiteQPoch (A * q * u) q n *
        Upstream.finiteQPoch (-c * q) q n *
        Upstream.finiteQPoch (A * q * u) q n *
        Upstream.finiteQPoch (-b * q) q n *
        Upstream.finiteQPoch (A * q ^ (N + 1)) q n)) *
    (q ^ (N + 2)) ^ n

noncomputable def auxiliaryFourTerm
    (A b c q u : ℂ) (N n : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q⁻¹ ^ N) q n *
      scaledInverseParameterDeformation q 1 u n *
      homogeneousPoch A b q n *
      Upstream.finiteQPoch (-c * q * u) q n) /
    (Upstream.finiteQPochhammer q n *
      Upstream.finiteQPoch (A * q * u) q n *
      Upstream.finiteQPoch (-c * q) q n *
      scaledInverseParameterDeformation
        q (-(q⁻¹ ^ N)) (b * u) n) *
    q ^ n

noncomputable def auxiliaryPrefactor
    (A b q u : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (A * q) q N *
      Upstream.finiteQPoch (-b * q * u) q N /
    (Upstream.finiteQPoch (A * q * u) q N *
      Upstream.finiteQPoch (-b * q) q N)

noncomputable def auxiliaryEightSum
    (A b c q u : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), auxiliaryEightTerm A b c q u N n

noncomputable def auxiliaryFourSum
    (A b c q u : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), auxiliaryFourTerm A b c q u N n

theorem scaledDeformation_div_parameter_mul_pow
    (q C b u : ℂ) (hb : b ≠ 0) (n : ℕ) :
    scaledInverseParameterDeformation q (C / b) u n * b ^ n =
      scaledInverseParameterDeformation q C (b * u) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [scaledInverseParameterDeformation_succ,
        scaledInverseParameterDeformation_succ, pow_succ, ← ih]
      field_simp [hb]

theorem standardEightTerm_eq_auxiliary
    (A b c q u : ℂ) (N n : ℕ)
    (hA : A ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0) :
    watsonStandardEightPhiTerm
        A q (1 / u) (-A / c) (1 / u) (-A / b) N n =
      auxiliaryEightTerm A b c q u N n := by
  rw [watsonStandardEightPhiTerm_eq_homogeneous
    A q (1 / u) (-A / c) (-A / b) u N n
    (one_div_ne_zero hu) (div_ne_zero (neg_ne_zero.mpr hA) hc)
    (div_ne_zero (neg_ne_zero.mpr hA) hb) hu]
  have hBeta := finitePoch_div_mul_pow_eq_scaledDeformation
    q 1 u hu n
  have hbPoch := literalPoch_mul_pow_eq_homogeneousPoch A b q hb n
  have hcPoch := literalPoch_mul_pow_eq_homogeneousPoch A c q hc n
  have hLowerBeta : A * q / (1 / u) = A * q * u := by
    field_simp [hu]
  have hLowerC : A * q / (-A / c) = -c * q := by
    field_simp [hA, hc]
  have hLowerB : A * q / (-A / b) = -b * q := by
    field_simp [hA, hb]
  have hargument :
      A ^ 2 * q ^ (N + 2) / ((1 / u) * (-A / c) * (-A / b)) =
        b * c * u * q ^ (N + 2) := by
    field_simp [hA, hb, hc, hu]
  have hblocks :
      Upstream.finiteQPoch (1 / u) q n *
          Upstream.finiteQPoch (-A / c) q n *
          scaledInverseParameterDeformation q 1 u n *
          Upstream.finiteQPoch (-A / b) q n *
          (b * c * u * q ^ (N + 2)) ^ n =
        homogeneousPoch A b q n * homogeneousPoch A c q n *
          scaledInverseParameterDeformation q 1 u n *
          scaledInverseParameterDeformation q 1 u n *
          (q ^ (N + 2)) ^ n := by
    rw [mul_pow, mul_pow, mul_pow]
    rw [show Upstream.finiteQPoch (1 / u) q n *
          Upstream.finiteQPoch (-A / c) q n *
          scaledInverseParameterDeformation q 1 u n *
          Upstream.finiteQPoch (-A / b) q n *
          (b ^ n * c ^ n * u ^ n * (q ^ (N + 2)) ^ n) =
        (Upstream.finiteQPoch (-A / b) q n * b ^ n) *
          (Upstream.finiteQPoch (-A / c) q n * c ^ n) *
          (Upstream.finiteQPoch (1 / u) q n * u ^ n) *
          scaledInverseParameterDeformation q 1 u n *
          (q ^ (N + 2)) ^ n by ring,
      hbPoch, hcPoch, hBeta]
  have hblocks' :
      Upstream.finiteQPoch (1 * u⁻¹) q n *
          Upstream.finiteQPoch (-A * c⁻¹) q n *
          scaledInverseParameterDeformation q 1 u n *
          Upstream.finiteQPoch (-A * b⁻¹) q n *
          (b * c * u * q ^ (N + 2)) ^ n =
        homogeneousPoch A b q n * homogeneousPoch A c q n *
          scaledInverseParameterDeformation q 1 u n *
          scaledInverseParameterDeformation q 1 u n *
          (q ^ (N + 2)) ^ n := by
    simpa only [div_eq_mul_inv] using hblocks
  unfold watsonHomogeneousEightPhiTerm auxiliaryEightTerm
  rw [hLowerBeta, hLowerC, hLowerB, hargument]
  simp only [div_eq_mul_inv]
  rw [show (1 - A * q ^ (2 * n)) * (1 - A)⁻¹ *
          (Upstream.finiteQPoch A q n *
            Upstream.finiteQPoch (1 * u⁻¹) q n *
            Upstream.finiteQPoch (-A * c⁻¹) q n *
            scaledInverseParameterDeformation q 1 u n *
            Upstream.finiteQPoch (-A * b⁻¹) q n *
            Upstream.finiteQPoch (q⁻¹ ^ N) q n *
            (Upstream.finiteQPoch q q n *
                Upstream.finiteQPoch (A * q * u) q n *
                Upstream.finiteQPoch (-c * q) q n *
                Upstream.finiteQPoch (A * q * u) q n *
                Upstream.finiteQPoch (-b * q) q n *
                Upstream.finiteQPoch (A * q ^ (N + 1)) q n)⁻¹) *
            (b * c * u * q ^ (N + 2)) ^ n =
        (1 - A * q ^ (2 * n)) * (1 - A)⁻¹ *
          Upstream.finiteQPoch A q n *
          (Upstream.finiteQPoch (1 * u⁻¹) q n *
            Upstream.finiteQPoch (-A * c⁻¹) q n *
            scaledInverseParameterDeformation q 1 u n *
            Upstream.finiteQPoch (-A * b⁻¹) q n *
            (b * c * u * q ^ (N + 2)) ^ n) *
          Upstream.finiteQPoch (q⁻¹ ^ N) q n *
          (Upstream.finiteQPoch q q n *
              Upstream.finiteQPoch (A * q * u) q n *
              Upstream.finiteQPoch (-c * q) q n *
              Upstream.finiteQPoch (A * q * u) q n *
              Upstream.finiteQPoch (-b * q) q n *
              Upstream.finiteQPoch (A * q ^ (N + 1)) q n)⁻¹ by ring,
    hblocks']
  ring

theorem standardFourTerm_eq_auxiliary
    (A b c q u : ℂ) (N n : ℕ)
    (hA : A ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0) :
    watsonStandardFourPhiTerm
        A q (1 / u) (-A / c) (1 / u) (-A / b) N n =
      auxiliaryFourTerm A b c q u N n := by
  rw [watsonStandardFourPhiTerm_eq_homogeneous
    A q (1 / u) (-A / c) (-A / b) u N n hA hu]
  have hLowerBeta : A * q / (1 / u) = A * q * u := by
    field_simp [hu]
  have hLowerC : A * q / (-A / c) = -c * q := by
    field_simp [hA, hc]
  have hUpper : A * q / ((1 / u) * (-A / c)) = -c * q * u := by
    field_simp [hA, hc, hu]
  have hC : (-A / b) * q⁻¹ ^ N / A = -(q⁻¹ ^ N) / b := by
    field_simp [hA, hb]
  have hscale := scaledDeformation_div_parameter_mul_pow
    q (-(q⁻¹ ^ N)) b u hb n
  have hbPoch := literalPoch_mul_pow_eq_homogeneousPoch A b q hb n
  have hratio :
      Upstream.finiteQPoch (-A / b) q n *
          (scaledInverseParameterDeformation q
            (-(q⁻¹ ^ N) / b) u n)⁻¹ =
        homogeneousPoch A b q n *
          (scaledInverseParameterDeformation
            q (-(q⁻¹ ^ N)) (b * u) n)⁻¹ := by
    rw [← hbPoch, ← hscale]
    field_simp [pow_ne_zero n hb]
  have hratio' :
      Upstream.finiteQPoch (-A * b⁻¹) q n *
          (scaledInverseParameterDeformation q
            (-(q⁻¹ ^ N) * b⁻¹) u n)⁻¹ =
        homogeneousPoch A b q n *
          (scaledInverseParameterDeformation
            q (-(q⁻¹ ^ N)) (b * u) n)⁻¹ := by
    simpa only [div_eq_mul_inv] using hratio
  unfold watsonHomogeneousFourPhiTerm auxiliaryFourTerm
  rw [hLowerBeta, hLowerC, hUpper, hC]
  simp only [div_eq_mul_inv]
  rw [show Upstream.finiteQPoch (q⁻¹ ^ N) q n *
          scaledInverseParameterDeformation q 1 u n *
          Upstream.finiteQPoch (-A * b⁻¹) q n *
          Upstream.finiteQPoch (-c * q * u) q n *
          (Upstream.finiteQPochhammer q n *
              Upstream.finiteQPoch (A * q * u) q n *
              Upstream.finiteQPoch (-c * q) q n *
              scaledInverseParameterDeformation q
                (-(q⁻¹ ^ N) * b⁻¹) u n)⁻¹ *
          q ^ n =
        Upstream.finiteQPoch (q⁻¹ ^ N) q n *
          scaledInverseParameterDeformation q 1 u n *
          Upstream.finiteQPoch (-c * q * u) q n *
          (Upstream.finiteQPochhammer q n *
              Upstream.finiteQPoch (A * q * u) q n *
              Upstream.finiteQPoch (-c * q) q n)⁻¹ *
          (Upstream.finiteQPoch (-A * b⁻¹) q n *
            (scaledInverseParameterDeformation q
              (-(q⁻¹ ^ N) * b⁻¹) u n)⁻¹) * q ^ n by ring,
    hratio']
  ring

theorem standardPrefactor_eq_auxiliary
    (A b q u : ℂ) (N : ℕ)
    (hA : A ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) :
    watsonStandardPrefactor A q (1 / u) (-A / b) N =
      auxiliaryPrefactor A b q u N := by
  rw [watsonStandardPrefactor_eq_homogeneous
    A q (-A / b) u N (div_ne_zero (neg_ne_zero.mpr hA) hb) hu]
  have hnum : A * q * u / (-A / b) = -b * q * u := by
    field_simp [hA, hb]
  have hden : A * q / (-A / b) = -b * q := by
    field_simp [hA, hb]
  unfold watsonHomogeneousPrefactor auxiliaryPrefactor
  rw [hnum, hden]

theorem auxiliaryFiniteIdentity_of_regular
    (A b c q u : ℂ) (N : ℕ)
    (hA : A ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0)
    (hreg : WatsonFiniteRegular
      A q (1 / u) (-A / c) (1 / u) (-A / b) N) :
    auxiliaryEightSum A b c q u N =
      auxiliaryPrefactor A b q u N *
        auxiliaryFourSum A b c q u N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    A q (1 / u) (-A / c) (1 / u) (-A / b) N hreg
  unfold auxiliaryEightSum auxiliaryFourSum
  calc
    _ = ∑ n ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            A q (1 / u) (-A / c) (1 / u) (-A / b) N n := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (standardEightTerm_eq_auxiliary
            A b c q u N n hA hb hc hu).symm
    _ = watsonStandardPrefactor A q (1 / u) (-A / b) N *
          ∑ n ∈ Finset.range (N + 1),
            watsonStandardFourPhiTerm
              A q (1 / u) (-A / c) (1 / u) (-A / b) N n := hwatson
    _ = auxiliaryPrefactor A b q u N *
          ∑ n ∈ Finset.range (N + 1),
            auxiliaryFourTerm A b c q u N n := by
          rw [standardPrefactor_eq_auxiliary A b q u N hA hb hu]
          congr 1
          apply Finset.sum_congr rfl
          intro n hn
          exact standardFourTerm_eq_auxiliary
            A b c q u N n hA hb hc hu

theorem continuousAt_auxiliaryEightTerm
    (A b c q : ℂ) (N n : ℕ)
    (hqden : Upstream.finiteQPoch q q n ≠ 0)
    (hcden : Upstream.finiteQPoch (-c * q) q n ≠ 0)
    (hbden : Upstream.finiteQPoch (-b * q) q n ≠ 0)
    (htail : Upstream.finiteQPoch (A * q ^ (N + 1)) q n ≠ 0) :
    ContinuousAt (fun u : ℂ => auxiliaryEightTerm A b c q u N n) 0 := by
  unfold auxiliaryEightTerm homogeneousPoch
  fun_prop (disch := simp_all [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter])

theorem continuousAt_auxiliaryFourTerm
    (A b c q : ℂ) (N n : ℕ)
    (hq : q ≠ 0)
    (hqden : Upstream.finiteQPochhammer q n ≠ 0)
    (hcden : Upstream.finiteQPoch (-c * q) q n ≠ 0) :
    ContinuousAt (fun u : ℂ => auxiliaryFourTerm A b c q u N n) 0 := by
  have hscaled :
      scaledInverseParameterDeformation
        q (-(q⁻¹ ^ N)) (b * 0) n ≠ 0 := by
    rw [mul_zero, scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero
      (pow_ne_zero n (neg_ne_zero.mpr
        (neg_ne_zero.mpr (pow_ne_zero N (inv_ne_zero hq)))))
      (pow_ne_zero _ hq)
  unfold auxiliaryFourTerm homogeneousPoch
  fun_prop (disch := simp_all [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter])

theorem continuousAt_auxiliaryPrefactor
    (A b q : ℂ) (N : ℕ)
    (hbden : Upstream.finiteQPoch (-b * q) q N ≠ 0) :
    ContinuousAt (fun u : ℂ => auxiliaryPrefactor A b q u N) 0 := by
  unfold auxiliaryPrefactor
  fun_prop (disch := simp_all [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter])

/-- Static nonvanishing data for the diagonal Watson specialization.  The
moving reciprocal and linear products are handled separately by eventual
regularity along the homogeneous coordinate. -/
structure AuxiliaryFiniteRegular
    (A b c q : ℂ) (N : ℕ) : Prop where
  scalars : A ≠ 0 ∧ q ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 1 - A ≠ 0
  qN : Upstream.finiteQPoch q q N ≠ 0
  Aq2N1 : Upstream.finiteQPoch (A * q) q (2 * N + 1) ≠ 0
  upperC : Upstream.finiteQPoch (-A / c) q N ≠ 0
  upperB : Upstream.finiteQPoch (-A / b) q N ≠ 0
  lowerC : Upstream.finiteQPoch (-c * q) q N ≠ 0
  lowerB : Upstream.finiteQPoch (-b * q) q N ≠ 0

theorem eventually_watsonFiniteRegular
    (A b c q : ℂ) (N : ℕ) (hstatic : AuxiliaryFiniteRegular A b c q N)
    {u : ℕ → ℂ} (hu : Tendsto u atTop (nhds 0))
    (hu0 : ∀ M, u M ≠ 0) :
    ∀ᶠ M in atTop, WatsonFiniteRegular
      A q (1 / u M) (-A / c) (1 / u M) (-A / b) N := by
  rcases hstatic.scalars with ⟨hA, hq, hb, hc, hA1⟩
  have hrecip := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 q 1 1 hq one_ne_zero one_ne_zero N
  have hlinearA := eventually_finiteQPoch_linear_ne_zero
    hu (A * q) q N
  have hlinearC := eventually_finiteQPoch_linear_ne_zero
    hu (-c * q) q (N + 1)
  have hlinearB := eventually_finiteQPoch_linear_ne_zero
    hu (-b * q) q (N + 1)
  have hterminating := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 q (-(q⁻¹ ^ N)) b hq
      (neg_ne_zero.mpr (pow_ne_zero N (inv_ne_zero hq))) hb N
  filter_upwards [hrecip, hlinearA, hlinearC, hlinearB, hterminating]
      with M hrecipM hlinearAM hlinearCM hlinearBM hterminatingM
  refine ⟨?_, hstatic.qN, hstatic.Aq2N1, ?_, ?_, ?_, ?_⟩
  · exact ⟨hA, hq, one_div_ne_zero (hu0 M),
      div_ne_zero (neg_ne_zero.mpr hA) hc,
      one_div_ne_zero (hu0 M),
      div_ne_zero (neg_ne_zero.mpr hA) hb, hA1⟩
  · exact ⟨by simpa using hrecipM, hstatic.upperC,
      by simpa using hrecipM, hstatic.upperB⟩
  · have hAq : A * q / (1 / u M) = (A * q) * u M := by
      field_simp [hu0 M]
    have hC : A * q / (-A / c) = -c * q := by
      field_simp [hA, hc]
    have hB : A * q / (-A / b) = -b * q := by
      field_simp [hA, hb]
    exact ⟨by simpa [hAq] using hlinearAM, by simpa [hC] using hstatic.lowerC,
      by simpa [hAq] using hlinearAM, by simpa [hB] using hstatic.lowerB⟩
  · have hC : A * q / ((1 / u M) * (-A / c)) = (-c * q) * u M := by
      field_simp [hA, hc, hu0 M]
    have hB : A * q / ((1 / u M) * (-A / b)) = (-b * q) * u M := by
      field_simp [hA, hb, hu0 M]
    constructor
    · rw [hC]
      exact hlinearCM
    · rw [hB]
      exact hlinearBM
  · have hterm :
        (1 / u M) * (-A / b) * q⁻¹ ^ N / A =
          (-(q⁻¹ ^ N)) / (b * u M) := by
      field_simp [hA, hb, hu0 M]
    rw [hterm]
    exact hterminatingM

theorem continuousAt_auxiliaryEightSum
    (A b c q : ℂ) (N : ℕ)
    (hqden : ∀ n ≤ N, Upstream.finiteQPoch q q n ≠ 0)
    (hcden : ∀ n ≤ N, Upstream.finiteQPoch (-c * q) q n ≠ 0)
    (hbden : ∀ n ≤ N, Upstream.finiteQPoch (-b * q) q n ≠ 0)
    (htail : ∀ n ≤ N,
      Upstream.finiteQPoch (A * q ^ (N + 1)) q n ≠ 0) :
    ContinuousAt (fun u : ℂ => auxiliaryEightSum A b c q u N) 0 := by
  unfold auxiliaryEightSum
  apply continuousAt_finset_sum
  intro n hn
  have hnN : n ≤ N := by simpa using hn
  exact continuousAt_auxiliaryEightTerm A b c q N n
    (hqden n hnN) (hcden n hnN) (hbden n hnN) (htail n hnN)

theorem continuousAt_auxiliaryFourSum
    (A b c q : ℂ) (N : ℕ)
    (hq : q ≠ 0)
    (hqden : ∀ n ≤ N, Upstream.finiteQPochhammer q n ≠ 0)
    (hcden : ∀ n ≤ N, Upstream.finiteQPoch (-c * q) q n ≠ 0) :
    ContinuousAt (fun u : ℂ => auxiliaryFourSum A b c q u N) 0 := by
  unfold auxiliaryFourSum
  apply continuousAt_finset_sum
  intro n hn
  have hnN : n ≤ N := by simpa using hn
  exact continuousAt_auxiliaryFourTerm A b c q N n hq
    (hqden n hnN) (hcden n hnN)

theorem auxiliaryFiniteIdentity_zero_of_eventually_regular
    (A b c q : ℂ) (N : ℕ) (u : ℕ → ℂ)
    (hA : A ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : Tendsto u atTop (nhds 0))
    (hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ WatsonFiniteRegular
        A q (1 / u M) (-A / c) (1 / u M) (-A / b) N)
    (height : ContinuousAt
      (fun z : ℂ => auxiliaryEightSum A b c q z N) 0)
    (hprefactor : ContinuousAt
      (fun z : ℂ => auxiliaryPrefactor A b q z N) 0)
    (hfour : ContinuousAt
      (fun z : ℂ => auxiliaryFourSum A b c q z N) 0) :
    auxiliaryEightSum A b c q 0 N =
      auxiliaryPrefactor A b q 0 N *
        auxiliaryFourSum A b c q 0 N := by
  have heq : ∀ᶠ M in atTop,
      auxiliaryEightSum A b c q (u M) N =
        auxiliaryPrefactor A b q (u M) N *
          auxiliaryFourSum A b c q (u M) N := by
    filter_upwards [hregular] with M hM
    exact auxiliaryFiniteIdentity_of_regular
      A b c q (u M) N hA hb hc hM.1 hM.2
  have heq' : ∀ᶠ M in atTop,
      auxiliaryPrefactor A b q (u M) N *
          auxiliaryFourSum A b c q (u M) N =
        auxiliaryEightSum A b c q (u M) N :=
    heq.mono fun _ hM => hM.symm
  have hrhs := (hprefactor.tendsto.comp hu).mul (hfour.tendsto.comp hu)
  exact tendsto_nhds_unique (height.tendsto.comp hu) (hrhs.congr' heq')

theorem auxiliaryFiniteIdentity_zero
    (A b c q : ℂ) (N : ℕ)
    (hqnorm : ‖q‖ < 1)
    (hstatic : AuxiliaryFiniteRegular A b c q N) :
    auxiliaryEightSum A b c q 0 N =
      auxiliaryPrefactor A b q 0 N *
        auxiliaryFourSum A b c q 0 N := by
  rcases hstatic.scalars with ⟨hA, hq, hb, hc, hA1⟩
  let u : ℕ → ℂ := fun M => q ^ (M + 1)
  have hu : Tendsto u atTop (nhds 0) := by
    dsimp [u]
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm).mul_const q
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hq
  have hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ WatsonFiniteRegular
        A q (1 / u M) (-A / c) (1 / u M) (-A / b) N := by
    filter_upwards [eventually_watsonFiniteRegular
      A b c q N hstatic hu hu0] with M hM
    exact ⟨hu0 M, hM⟩
  have hqden : ∀ n ≤ N, Upstream.finiteQPoch q q n ≠ 0 :=
    fun n hn => finiteQPoch_prefix_ne_zero_of_le q q hn hstatic.qN
  have hqhammer : ∀ n ≤ N, Upstream.finiteQPochhammer q n ≠ 0 :=
    fun n hn => finiteQPochhammer_prefix_ne_zero_of_le q hn hstatic.qN
  have hcden : ∀ n ≤ N, Upstream.finiteQPoch (-c * q) q n ≠ 0 :=
    fun n hn => finiteQPoch_prefix_ne_zero_of_le (-c * q) q hn hstatic.lowerC
  have hbden : ∀ n ≤ N, Upstream.finiteQPoch (-b * q) q n ≠ 0 :=
    fun n hn => finiteQPoch_prefix_ne_zero_of_le (-b * q) q hn hstatic.lowerB
  have htail : ∀ n ≤ N,
      Upstream.finiteQPoch (A * q ^ (N + 1)) q n ≠ 0 := by
    intro n hn
    have hlong : Upstream.finiteQPoch (A * q) q (N + n) ≠ 0 :=
      finiteQPoch_prefix_ne_zero_of_le (A * q) q (by omega) hstatic.Aq2N1
    rw [finiteQPoch_add] at hlong
    have hright := (mul_ne_zero_iff.mp hlong).2
    convert hright using 1 <;> (try rfl)
    rw [pow_succ]
    ring_nf
  exact auxiliaryFiniteIdentity_zero_of_eventually_regular
    A b c q N u hA hb hc hu hregular
    (continuousAt_auxiliaryEightSum A b c q N hqden hcden hbden htail)
    (continuousAt_auxiliaryPrefactor A b q N hstatic.lowerB)
    (continuousAt_auxiliaryFourSum A b c q N hq hqhammer hcden)

theorem auxiliaryPrefactor_zero (A b q : ℂ) (N : ℕ) :
    auxiliaryPrefactor A b q 0 N =
      Upstream.finiteQPoch (A * q) q N /
        Upstream.finiteQPoch (-b * q) q N := by
  simp [auxiliaryPrefactor,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]

theorem auxiliaryEightTerm_zero (A b c q : ℂ) (N n : ℕ) :
    auxiliaryEightTerm A b c q 0 N n =
      (1 - A * q ^ (2 * n)) / (1 - A) *
        ((Upstream.finiteQPoch A q n * homogeneousPoch A b q n *
            homogeneousPoch A c q n *
            q ^ (2 * Nat.choose n 2) *
            Upstream.finiteQPoch (q⁻¹ ^ N) q n) /
          (Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (-c * q) q n *
            Upstream.finiteQPoch (-b * q) q n *
            Upstream.finiteQPoch (A * q ^ (N + 1)) q n)) *
        q ^ ((N + 2) * n) := by
  unfold auxiliaryEightTerm
  rw [scaledInverseParameterDeformation_at_zero]
  have hsign :
      (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, show n + n = 2 * n by omega]
    simp [pow_mul]
  have hdeform :
      ((-1 : ℂ) ^ n * q ^ Nat.choose n 2) *
          ((-1 : ℂ) ^ n * q ^ Nat.choose n 2) =
        q ^ (2 * Nat.choose n 2) := by
    rw [show ((-1 : ℂ) ^ n * q ^ Nat.choose n 2) *
          ((-1 : ℂ) ^ n * q ^ Nat.choose n 2) =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (q ^ Nat.choose n 2 * q ^ Nat.choose n 2) by ring,
      hsign, one_mul, ← pow_add,
      show Nat.choose n 2 + Nat.choose n 2 =
        2 * Nat.choose n 2 by omega]
  simp only [mul_zero,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
    mul_one]
  rw [show Upstream.finiteQPoch A q n * homogeneousPoch A b q n *
          homogeneousPoch A c q n *
          ((-1 : ℂ) ^ n * q ^ Nat.choose n 2) *
          ((-1 : ℂ) ^ n * q ^ Nat.choose n 2) *
          Upstream.finiteQPoch (q⁻¹ ^ N) q n =
        Upstream.finiteQPoch A q n * homogeneousPoch A b q n *
          homogeneousPoch A c q n *
          (((-1 : ℂ) ^ n * q ^ Nat.choose n 2) *
            ((-1 : ℂ) ^ n * q ^ Nat.choose n 2)) *
          Upstream.finiteQPoch (q⁻¹ ^ N) q n by ring,
    hdeform, pow_mul]
  ring

theorem auxiliaryFourTerm_zero (A b c q : ℂ) (N n : ℕ)
    (hq : q ≠ 0) :
    auxiliaryFourTerm A b c q 0 N n =
      (-1 : ℂ) ^ n * Upstream.finiteQPoch (q⁻¹ ^ N) q n *
          homogeneousPoch A b q n * q ^ (N * n + n) /
        (Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch (-c * q) q n) := by
  unfold auxiliaryFourTerm
  rw [scaledInverseParameterDeformation_at_zero]
  simp only [mul_zero]
  rw [scaledInverseParameterDeformation_at_zero]
  simp only [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
    RNotesQseries.qPoch_q_eq_qPochhammer]
  have hqinv : (q⁻¹ ^ N) ^ n * q ^ (N * n) = 1 := by
    rw [← pow_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero (N * n) hq)]
  have hqinv' : ((1 / q) ^ N) ^ n * q ^ (N * n) = 1 := by
    simpa only [one_div] using hqinv
  field_simp [hq]
  rw [pow_add]
  rw [show Upstream.finiteQPoch ((1 / q) ^ N) q n *
          homogeneousPoch A b q n * ((1 / q) ^ N) ^ n *
          (q ^ (N * n) * q ^ n) =
        Upstream.finiteQPoch ((1 / q) ^ N) q n *
          homogeneousPoch A b q n *
          (((1 / q) ^ N) ^ n * q ^ (N * n)) * q ^ n by ring,
    hqinv']
  ring

theorem one_sub_mul_shiftedPoch (A q : ℂ) (N : ℕ) :
    (1 - A) * Upstream.finiteQPoch (A * q) q N =
      Upstream.finiteQPoch A q (N + 1) := by
  have hsplit := finiteQPoch_add A q 1 N
  have hone : Upstream.finiteQPoch A q 1 = 1 - A := by simp
  rw [show N + 1 = 1 + N by omega, hsplit, hone]
  congr 2
  ring

theorem terminatingParameter_solved (q : ℂ) (hq : q ≠ 0)
    (hqnorm : ‖q‖ < 1) (N n : ℕ) (hn : n ≤ N) :
    Upstream.finiteQPoch (q⁻¹ ^ N) q n =
      ((-1 : ℂ) ^ n * q ^ Nat.choose n 2 *
        Upstream.finiteQPoch q q N) /
      (q ^ (N * n) * Upstream.finiteQPoch q q (N - n)) := by
  have hqtail := finiteEulerPochhammer_ne_zero q hqnorm (N - n)
  have hden :
      q ^ (N * n) * Upstream.finiteQPoch q q (N - n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) hqtail
  apply (eq_div_iff hden).2
  simpa [RNotesQseries.qPoch_q_eq_qPochhammer,
    mul_assoc, mul_left_comm, mul_comm] using
      (terminatingParameter_cleared q hq N n hn)

theorem one_sub_mul_auxiliaryEightTerm_zero_eq_rightCutoffTerm
    (A b c q : ℂ) (N n : ℕ) (hqnorm : ‖q‖ < 1)
    (hstatic : AuxiliaryFiniteRegular A b c q N) (hn : n ≤ N) :
    (1 - A) * auxiliaryEightTerm A b c q 0 N n =
      rightCutoffTerm A b c q N n := by
  rcases hstatic.scalars with ⟨hA, hq, hb, hc, hA1⟩
  have hqn := finiteQPoch_prefix_ne_zero_of_le q q hn hstatic.qN
  have hqtail := finiteEulerPochhammer_ne_zero q hqnorm (N - n)
  have hbn := finiteQPoch_prefix_ne_zero_of_le
    (-b * q) q hn hstatic.lowerB
  have hcn := finiteQPoch_prefix_ne_zero_of_le
    (-c * q) q hn hstatic.lowerC
  have hAtail : Upstream.finiteQPoch (A * q ^ (N + 1)) q n ≠ 0 := by
    have hlong : Upstream.finiteQPoch (A * q) q (N + n) ≠ 0 :=
      finiteQPoch_prefix_ne_zero_of_le (A * q) q (by omega) hstatic.Aq2N1
    rw [finiteQPoch_add] at hlong
    have hright := (mul_ne_zero_iff.mp hlong).2
    convert hright using 1 <;> (try rfl)
    rw [pow_succ]
    ring_nf
  have hweight :
      q ^ (n * 2) * q ^ (n * N) * q ^ (Nat.choose n 2 * 3) =
        q ^ (n * N) * q ^ sourceExponent n := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    unfold sourceExponent RNotesQseries.triangular
    rw [RNotes.forward_triangular_eq_choose_add]
    ring
  have hweightA :
      q ^ (n * 4) * q ^ (n * N) * q ^ (Nat.choose n 2 * 3) =
        q ^ (n * 2) * q ^ (n * N) * q ^ sourceExponent n := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    unfold sourceExponent RNotesQseries.triangular
    rw [RNotes.forward_triangular_eq_choose_add]
    ring
  have hweightA' :
      A * q ^ (n * 4) * q ^ (n * N) * q ^ (Nat.choose n 2 * 3) =
        A * q ^ (n * 2) * q ^ (n * N) * q ^ sourceExponent n := by
    calc
      _ = A * (q ^ (n * 4) * q ^ (n * N) *
          q ^ (Nat.choose n 2 * 3)) := by ring
      _ = A * (q ^ (n * 2) * q ^ (n * N) *
          q ^ sourceExponent n) := by rw [hweightA]
      _ = _ := by ring
  rw [auxiliaryEightTerm_zero, rightCutoffTerm, rightCutoffCoeff,
    if_pos hn, terminatingParameter_solved q hq hqnorm N n hn]
  unfold rightTerm
  field_simp [hA1, hqn, hqtail, hbn, hcn, hAtail, pow_ne_zero _ hq]
  ring_nf
  rw [hweight, hweightA']

theorem one_sub_mul_auxiliaryPrefactor_zero_mul_fourTerm_eq_leftCutoffTerm
    (A b c q : ℂ) (N n : ℕ) (hqnorm : ‖q‖ < 1)
    (hstatic : AuxiliaryFiniteRegular A b c q N) (hn : n ≤ N) :
    (1 - A) * auxiliaryPrefactor A b q 0 N *
        auxiliaryFourTerm A b c q 0 N n =
      leftCutoffTerm A b c q N n := by
  rcases hstatic.scalars with ⟨hA, hq, hb, hc, hA1⟩
  have hqn := finiteQPoch_prefix_ne_zero_of_le q q hn hstatic.qN
  have hqtail := finiteEulerPochhammer_ne_zero q hqnorm (N - n)
  have hcn := finiteQPoch_prefix_ne_zero_of_le
    (-c * q) q hn hstatic.lowerC
  have hweight :
      q ^ n * q ^ (n * N) * q ^ Nat.choose n 2 =
        q ^ (n * N) * q ^ RNotesQseries.triangular n := by
    rw [← pow_add, ← pow_add]
    unfold RNotesQseries.triangular
    rw [RNotes.forward_triangular_eq_choose_add]
    ring
  have hsign : (-1 : ℂ) ^ (n * 2) = 1 := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [auxiliaryPrefactor_zero, auxiliaryFourTerm_zero A b c q N n hq,
    leftCutoffTerm, leftCutoffCoeff, if_pos hn, leftTerm,
    terminatingParameter_solved q hq hqnorm N n hn,
    ← one_sub_mul_shiftedPoch]
  field_simp [hstatic.lowerB, hqn, hqtail, hcn, pow_ne_zero _ hq]
  ring_nf
  rw [hweight, hsign, mul_one]

theorem finiteCutoffSum_identity
    (A b c q : ℂ) (N : ℕ) (hqnorm : ‖q‖ < 1)
    (hstatic : AuxiliaryFiniteRegular A b c q N) :
    (∑ n ∈ Finset.range (N + 1), leftCutoffTerm A b c q N n) =
      ∑ n ∈ Finset.range (N + 1), rightCutoffTerm A b c q N n := by
  have hendpoint := auxiliaryFiniteIdentity_zero A b c q N hqnorm hstatic
  calc
    _ = ∑ n ∈ Finset.range (N + 1),
          (1 - A) * auxiliaryPrefactor A b q 0 N *
            auxiliaryFourTerm A b c q 0 N n := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (one_sub_mul_auxiliaryPrefactor_zero_mul_fourTerm_eq_leftCutoffTerm
            A b c q N n hqnorm hstatic (by simpa using hn)).symm
    _ = (1 - A) * auxiliaryPrefactor A b q 0 N *
          auxiliaryFourSum A b c q 0 N := by
          unfold auxiliaryFourSum
          rw [Finset.mul_sum]
    _ = (1 - A) * auxiliaryEightSum A b c q 0 N := by
          rw [hendpoint]
          ring
    _ = ∑ n ∈ Finset.range (N + 1),
          (1 - A) * auxiliaryEightTerm A b c q 0 N n := by
          unfold auxiliaryEightSum
          rw [Finset.mul_sum]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro n hn
          exact one_sub_mul_auxiliaryEightTerm_zero_eq_rightCutoffTerm
            A b c q N n hqnorm hstatic (by simpa using hn)

theorem finiteCutoffTsum_identity
    (A b c q : ℂ) (N : ℕ) (hqnorm : ‖q‖ < 1)
    (hstatic : AuxiliaryFiniteRegular A b c q N) :
    (∑' n : ℕ, leftCutoffTerm A b c q N n) =
      ∑' n : ℕ, rightCutoffTerm A b c q N n := by
  have hleft :
      (∑' n : ℕ, leftCutoffTerm A b c q N n) =
        ∑ n ∈ Finset.range (N + 1), leftCutoffTerm A b c q N n := by
    apply tsum_eq_sum
    intro n hn
    have hnN : ¬n ≤ N := by
      intro hle
      exact hn (Finset.mem_range.mpr (by omega))
    simp [leftCutoffTerm, leftCutoffCoeff, hnN]
  have hright :
      (∑' n : ℕ, rightCutoffTerm A b c q N n) =
        ∑ n ∈ Finset.range (N + 1), rightCutoffTerm A b c q N n := by
    apply tsum_eq_sum
    intro n hn
    have hnN : ¬n ≤ N := by
      intro hle
      exact hn (Finset.mem_range.mpr (by omega))
    simp [rightCutoffTerm, rightCutoffCoeff, hnN]
  rw [hleft, hright]
  exact finiteCutoffSum_identity A b c q N hqnorm hstatic

/-- The smaller regular locus on which the conventional Watson proof and
both limit arguments are literal.  Its extra upper-product conditions are
proof-route conditions and are removed by continuity in the final theorem. -/
structure WatsonProofRegular (A b c q : ℂ) : Prop where
  chapter : chapterDomain q
  scalars : A ≠ 0 ∧ q ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 1 - A ≠ 0
  Aq : Chapter01.QGauss.DenominatorAdmissible (A * q) q
  upperC : ∀ n, Upstream.finiteQPoch (-A / c) q n ≠ 0
  upperB : ∀ n, Upstream.finiteQPoch (-A / b) q n ≠ 0
  lowerC : DenominatorAdmissible c q
  lowerB : DenominatorAdmissible b q

theorem WatsonProofRegular.toAuxiliaryFiniteRegular
    {A b c q : ℂ} (hreg : WatsonProofRegular A b c q) (N : ℕ) :
    AuxiliaryFiniteRegular A b c q N := by
  have hc : ∀ n, Upstream.finiteQPoch (-c * q) q n ≠ 0 := by
    simpa [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hreg.lowerC
  have hb : ∀ n, Upstream.finiteQPoch (-b * q) q n ≠ 0 := by
    simpa [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hreg.lowerB
  exact ⟨hreg.scalars, finiteEulerPochhammer_ne_zero q hreg.chapter N,
    hreg.Aq (2 * N + 1), hreg.upperC N, hreg.upperB N, hc N, hb N⟩

theorem statement_of_watsonProofRegular
    (A b c q : ℂ) (hreg : WatsonProofRegular A b c q) :
    statement A b c q := by
  have heq : ∀ N : ℕ,
      (∑' n : ℕ, leftCutoffTerm A b c q N n) =
        ∑' n : ℕ, rightCutoffTerm A b c q N n := fun N =>
    finiteCutoffTsum_identity A b c q N hreg.chapter
      (hreg.toAuxiliaryFiniteRegular N)
  have hleft := leftCutoffTerm_tsum_tendsto
    A b c q hreg.chapter hreg.lowerB hreg.lowerC
  have hright := rightCutoffTerm_tsum_tendsto
    A b c q hreg.chapter hreg.lowerB hreg.lowerC hreg.Aq
  unfold statement
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun N => (heq N).symm))

end


end RNotes.PartII.Chapter04.Entry_4_2_3


