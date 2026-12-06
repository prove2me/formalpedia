-- Prove2me | Definitions.hex_49.hex_29.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:52:13.016502+00:00
-- url     : https://prove2.me/theorems/49292bfb-2bc7-5f5a-bd10-1c866319b42a
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_EventualRegularity
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_EventualRegularity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_EventualRegularity of the rnote repository at 10f18208.

import Definitions.hex_6f.hex_d5.Def_RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousEndpoint
import Definitions.hex_1b.hex_e8.Def_RNotes_PartII_Chapter03_Entry_3_4_1_EventualRegularity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: eventual regularity of the centered Watson path

At fixed Cauchy radius `N`, the homogeneous endpoint theorem still needs a
sequence of ordinary Watson parameters on which every conventional quotient
is defined.  We use the canonical sequence

```text
  tau_M = (q^2)^(M+1).
```

The static centered products are controlled by forward/backward infinite
q-products.  Products whose parameter is linear in `tau_M` tend to
`(0;q^2)_k=1`; reciprocal products are first multiplied by the appropriate
power of `tau_M` and become finite deformation polynomials.  Thus only
finitely many exceptional values are excluded at each radius.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open RNotes.Foundation.FiniteWatson
open Filter Topology

/-! ## Finite-exception lemmas -/

/-- A finite q-Pochhammer with parameter linear in a null sequence is
eventually nonzero, because its endpoint is `(0;Q)_k=1`. -/
theorem eventually_finiteQPoch_linear_ne_zero
    {u : ℕ → ℂ} (hu : Tendsto u atTop (nhds 0))
    (c Q : ℂ) (k : ℕ) :
    ∀ᶠ M in atTop, Upstream.finiteQPoch (c * u M) Q k ≠ 0 := by
  have ht : Tendsto (fun M => Upstream.finiteQPoch (c * u M) Q k)
      atTop (nhds (Upstream.finiteQPoch (c * 0) Q k)) :=
    (continuous_finiteQPoch_parameter Q k).continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hu)
  have hne : Upstream.finiteQPoch (c * 0) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  exact ht.eventually_ne hne

/-- A reciprocal parameter has only finitely many singular values along a
nonzero null sequence.  Multiplication by `(c*u_M)^k` exposes the scaled
deformation polynomial, whose endpoint is nonzero when `C`, `Q`, and `c`
are nonzero. -/
theorem eventually_finiteQPoch_reciprocal_linear_ne_zero
    {u : ℕ → ℂ} (hu : Tendsto u atTop (nhds 0))
    (hu0 : ∀ M, u M ≠ 0) (Q C c : ℂ)
    (hQ : Q ≠ 0) (hC : C ≠ 0) (hc : c ≠ 0) (k : ℕ) :
    ∀ᶠ M in atTop,
      Upstream.finiteQPoch (C / (c * u M)) Q k ≠ 0 := by
  have hcontinuous : Continuous (fun t : ℂ =>
      scaledInverseParameterDeformation Q C t k) :=
    continuous_scaledInverseParameterDeformation_parameter Q C k
  have ht' : Tendsto (fun M =>
      scaledInverseParameterDeformation Q C (c * u M) k)
      atTop (nhds (scaledInverseParameterDeformation Q C (c * 0) k)) :=
    hcontinuous.continuousAt.tendsto.comp (tendsto_const_nhds.mul hu)
  have ht : Tendsto (fun M =>
      scaledInverseParameterDeformation Q C (c * u M) k)
      atTop (nhds (scaledInverseParameterDeformation Q C 0 k)) := by
    simpa using ht'
  have hendpoint : scaledInverseParameterDeformation Q C 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hQ)
  filter_upwards [ht.eventually_ne hendpoint] with M hM
  have hcu : c * u M ≠ 0 := mul_ne_zero hc (hu0 M)
  have hid := finitePoch_div_mul_pow_eq_scaledDeformation
    Q C (c * u M) hcu k
  intro hz
  apply hM
  rw [← hid, hz, zero_mul]

/-! ## Two-sided centered product data -/

/-- Forward/backward infinite products for every static family occurring in
the Entry 3.4.2 finite Watson specialization.  A pair for `x` controls all
finite blocks `(x*Q^-R;Q)_K`.  The shifted `aqQ` and `-aqQ` families are
listed separately because they occur as lower Watson parameters. -/
structure WatsonCauchyProductRegular (a q : ℂ) : Prop where
  S_forward : qPochhammerInfinity (a ^ 2 * (q ^ 2)) (q ^ 2) ≠ 0
  S_backward : qPochhammerInfinity (1 / a ^ 2) (q ^ 2) ≠ 0
  SQ_forward : qPochhammerInfinity (a ^ 2 * (q ^ 2) ^ 2) (q ^ 2) ≠ 0
  SQ_backward : qPochhammerInfinity (1 / (a ^ 2 * (q ^ 2))) (q ^ 2) ≠ 0
  aQ_forward : qPochhammerInfinity (a * (q ^ 2)) (q ^ 2) ≠ 0
  aQ_backward : qPochhammerInfinity (1 / a) (q ^ 2) ≠ 0
  aq_forward : qPochhammerInfinity (a * q) (q ^ 2) ≠ 0
  aq_backward : qPochhammerInfinity (q / a) (q ^ 2) ≠ 0
  aqQ_forward : qPochhammerInfinity (a * q * (q ^ 2)) (q ^ 2) ≠ 0
  aqQ_backward : qPochhammerInfinity (1 / (a * q)) (q ^ 2) ≠ 0
  negAq_forward : qPochhammerInfinity (-a * q) (q ^ 2) ≠ 0
  negAq_backward : qPochhammerInfinity (-q / a) (q ^ 2) ≠ 0
  negAqQ_forward : qPochhammerInfinity (-a * q * (q ^ 2)) (q ^ 2) ≠ 0
  negAqQ_backward : qPochhammerInfinity (-1 / (a * q)) (q ^ 2) ≠ 0
  q_forward : qPochhammerInfinity q (q ^ 2) ≠ 0

/-- The product package supplies every static denominator in the homogeneous
endpoint at radius `N`; the scaled `4phi3` deformation denominator is
nonzero directly from its signed triangular endpoint. -/
theorem finiteHomogeneousEndpointRegular_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    FiniteHomogeneousEndpointRegular a q N := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hS : S ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hQ0
  have hcancel2N : Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ0)]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold watsonHomogeneousEightPhiDenominator
    dsimp only
    have hqk := finiteEulerPochhammer_ne_zero Q hQ k
    have hb := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (a * Q) Q hQ0 hQ hprod.aQ_forward (by
        convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N k
    have hcQ := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (a * q * Q) Q hQ0 hQ hprod.aqQ_forward (by
        convert hprod.aqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N k
    have heQ := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (-a * q * Q) Q hQ0 hQ hprod.negAqQ_forward (by
        convert hprod.negAqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N k
    have hSQcenter := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (a ^ 2 * Q ^ 2) Q hQ0 hQ hprod.SQ_forward (by
        convert hprod.SQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) 0 k
    have hSQ : Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q k ≠ 0 := by
      simpa using hSQcenter
    have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
      simp [Upstream.finiteQPoch]
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero
          · exact mul_ne_zero hqk (by
              convert hb using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring)
          · exact (by
              convert hcQ using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring)
        · simpa using hzero
      · exact (by
          convert heQ using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring)
    · have hparameter :
          (S * Q⁻¹ ^ (2 * N)) * Q ^ (2 * N + 1) = a ^ 2 * Q ^ 2 := by
          rw [pow_succ]
          calc
            S * Q⁻¹ ^ (2 * N) * (Q ^ (2 * N) * Q) =
                S * (Q⁻¹ ^ (2 * N) * Q ^ (2 * N)) * Q := by ring
            _ = a ^ 2 * Q ^ 2 := by rw [hcancel2N]; dsimp [S]; ring
      change Upstream.finiteQPoch
        ((S * Q⁻¹ ^ (2 * N)) * Q ^ (2 * N + 1)) Q k ≠ 0
      rw [hparameter]
      exact hSQ
  · intro k
    unfold watsonHomogeneousFourPhiDenominator
    dsimp only
    have hqk := finiteEulerPochhammer_ne_zero Q hQ k
    have hb := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (a * Q) Q hQ0 hQ hprod.aQ_forward (by
        convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N k
    have hcQ := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (a * q * Q) Q hQ0 hQ hprod.aqQ_forward (by
        convert hprod.aqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N k
    have hC :
        ((-a * q) * Q⁻¹ ^ N * Q⁻¹ ^ (2 * N) /
          (S * Q⁻¹ ^ (2 * N))) ≠ 0 := by
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hq)
          (pow_ne_zero N (inv_ne_zero hQ0)))
          (pow_ne_zero (2 * N) (inv_ne_zero hQ0)))
        (mul_ne_zero hS (pow_ne_zero (2 * N) (inv_ne_zero hQ0)))
    have hdeform : scaledInverseParameterDeformation Q
        ((-a * q) * Q⁻¹ ^ N * Q⁻¹ ^ (2 * N) /
          (S * Q⁻¹ ^ (2 * N))) 0 k ≠ 0 := by
      rw [scaledInverseParameterDeformation_at_zero]
      exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
        (pow_ne_zero _ hQ0)
    have hqhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
      simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hqk
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hqhammer
      (by convert hb using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring))
      (by convert hcQ using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring)) hdeform
  · unfold watsonHomogeneousPrefactorDenominator
    dsimp only
    have heQ := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (-a * q * Q) Q hQ0 hQ hprod.negAqQ_forward (by
        convert hprod.negAqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N (2 * N)
    have hzero : Upstream.finiteQPoch (0 : ℂ) Q (2 * N) ≠ 0 := by
      simp [Upstream.finiteQPoch]
    have hzero' : Upstream.finiteQPoch
        ((S * Q⁻¹ ^ (2 * N)) * Q * 0) Q (2 * N) ≠ 0 := by
      simpa using hzero
    exact mul_ne_zero hzero' (by
      convert heQ using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring)

/-! ## Conventional Watson regularity along the canonical path -/

/-- Every field of the conventional Watson regularity facade is eventually
nonzero along `tau_M=Q^(M+1)`.  Static fields use the product package;
the four moving fields are handled by the finite-exception lemmas above. -/
theorem eventually_specializedWatsonRegularAt
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedWatsonRegularAt a q N ((q ^ 2) ^ (M + 1)) := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hS : S ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hQ0
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hQ0
  have hs : S * Q⁻¹ ^ (2 * N) ≠ 0 :=
    mul_ne_zero hS (pow_ne_zero _ (inv_ne_zero hQ0))
  have hb : (a * Q) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hQ0) (pow_ne_zero _ (inv_ne_zero hQ0))
  have hc : (a * q) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hq) (pow_ne_zero _ (inv_ne_zero hQ0))
  have he : (-a * q) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hq)
      (pow_ne_zero _ (inv_ne_zero hQ0))
  have h1s : 1 - S * Q⁻¹ ^ (2 * N) ≠ 0 := by
    have hcenter := Entry_3_4_1.finiteQPoch_centered_ne_zero
      S Q hQ0 hQ hprod.S_forward (by
        convert hprod.S_backward using 1 <;> (try rfl) <;> dsimp [S, Q]
        field_simp [ha, hq]) (2 * N) 1
    simpa [Upstream.finiteQPoch] using hcenter
  have hqN : Upstream.finiteQPoch Q Q (2 * N) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (2 * N)
  have hsq2N1 : Upstream.finiteQPoch
      ((S * Q⁻¹ ^ (2 * N)) * Q) Q (2 * (2 * N) + 1) ≠ 0 := by
    have hforward : qPochhammerInfinity (S * Q) Q ≠ 0 := by
      convert hprod.SQ_forward using 1 <;> (try rfl) <;> dsimp [S, Q] <;> ring
    have hbackward : qPochhammerInfinity (Q / (S * Q)) Q ≠ 0 := by
      convert hprod.SQ_backward using 1 <;> (try rfl) <;> dsimp [S, Q]
      field_simp [ha, hq]
    have hcenter := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (S * Q) Q hQ0 hQ hforward hbackward
      (2 * N) (4 * N + 1)
    convert hcenter using 1 <;> (try rfl) <;> ring
  have hbN := Entry_3_4_1.finiteQPoch_centered_ne_zero
    (a * Q) Q hQ0 hQ hprod.aQ_forward (by
      convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [ha, hq]) N (2 * N)
  have hcN := Entry_3_4_1.finiteQPoch_centered_ne_zero
    (a * q) Q hQ0 hQ hprod.aq_forward (by
      convert hprod.aq_backward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [ha, hq]) N (2 * N)
  have heN := Entry_3_4_1.finiteQPoch_centered_ne_zero
    (-a * q) Q hQ0 hQ hprod.negAq_forward (by
      convert hprod.negAq_backward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [ha, hq]) N (2 * N)
  have hlowerB : Upstream.finiteQPoch
      ((S * Q⁻¹ ^ (2 * N)) * Q / ((a * Q) * Q⁻¹ ^ N))
        Q (2 * N) ≠ 0 := by
    convert hbN using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring
  have hlowerC : Upstream.finiteQPoch
      ((S * Q⁻¹ ^ (2 * N)) * Q / ((a * q) * Q⁻¹ ^ N))
        Q (2 * N) ≠ 0 := by
    have hcQ := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (a * q * Q) Q hQ0 hQ hprod.aqQ_forward (by
        convert hprod.aqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N (2 * N)
    convert hcQ using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring
  have hlowerE : Upstream.finiteQPoch
      ((S * Q⁻¹ ^ (2 * N)) * Q / ((-a * q) * Q⁻¹ ^ N))
        Q (2 * N) ≠ 0 := by
    have heQ := Entry_3_4_1.finiteQPoch_centered_ne_zero
      (-a * q * Q) Q hQ0 hQ hprod.negAqQ_forward (by
        convert hprod.negAqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
        field_simp [ha, hq]) N (2 * N)
    convert heQ using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring
  have hbalanceBC : Upstream.finiteQPoch
      ((S * Q⁻¹ ^ (2 * N)) * Q /
        (((a * Q) * Q⁻¹ ^ N) * ((a * q) * Q⁻¹ ^ N)))
        Q (2 * N + 1) ≠ 0 := by
    have hqprefix := finiteQPoch_ne_zero_of_norm_lt_one
      q Q hqn hQ (2 * N + 1)
    convert hqprefix using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring
  have hR : Q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hQ0)
  have hR2 : Q⁻¹ ^ (2 * N) = (Q⁻¹ ^ N) ^ 2 := by
    rw [← pow_mul, show N * 2 = 2 * N by omega]
  have hdEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q 1 (-1 / (Q⁻¹ ^ N)) hQ0 one_ne_zero
      (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hR) (2 * N)
  have hlowerDEvent := eventually_finiteQPoch_linear_ne_zero hu
    (-S * Q * Q⁻¹ ^ N) Q (2 * N)
  have hbalanceDEEvent := eventually_finiteQPoch_linear_ne_zero hu
    (S * Q / (a * q)) Q (2 * N + 1)
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q 1 (S / ((a * q) * (Q⁻¹ ^ N) ^ 2)) hQ0 one_ne_zero
      (div_ne_zero hS (mul_ne_zero (mul_ne_zero ha hq) (pow_ne_zero 2 hR)))
      (2 * N)
  filter_upwards [hdEvent, hlowerDEvent, hbalanceDEEvent, htermEvent] with
    M hdM hlowerDM hbalanceDEM htermM
  have hparamD :
      (-1 / u M) * Q⁻¹ ^ N = 1 / ((-1 / (Q⁻¹ ^ N)) * u M) := by
    field_simp [hu0 M, hR]
  have hparamLowerD :
      ((S * Q⁻¹ ^ (2 * N)) * Q) /
          ((-1 / u M) * Q⁻¹ ^ N) =
        (-S * Q * Q⁻¹ ^ N) * u M := by
    rw [hR2]
    field_simp [hS, hR, hu0 M]
  have hparamBalanceDE :
      ((S * Q⁻¹ ^ (2 * N)) * Q) /
          (((-1 / u M) * Q⁻¹ ^ N) *
            ((-a * q) * Q⁻¹ ^ N)) =
        (S * Q / (a * q)) * u M := by
    rw [hR2]
    field_simp [ha, hq, hS, hR, hu0 M]
  have hparamTerminating :
      (((-1 / u M) * Q⁻¹ ^ N) *
          ((-a * q) * Q⁻¹ ^ N) * Q⁻¹ ^ (2 * N)) /
          (S * Q⁻¹ ^ (2 * N)) =
        1 / ((S / ((a * q) * (Q⁻¹ ^ N) ^ 2)) * u M) := by
    rw [hR2]
    field_simp [ha, hq, hS, hR, hu0 M]
  have hdM' : Upstream.finiteQPoch
      ((-1 / u M) * Q⁻¹ ^ N) Q (2 * N) ≠ 0 := by
    rw [hparamD]
    exact hdM
  have hlowerDM' : Upstream.finiteQPoch
      (((S * Q⁻¹ ^ (2 * N)) * Q) /
        ((-1 / u M) * Q⁻¹ ^ N)) Q (2 * N) ≠ 0 := by
    rw [hparamLowerD]
    exact hlowerDM
  have hbalanceDEM' : Upstream.finiteQPoch
      (((S * Q⁻¹ ^ (2 * N)) * Q) /
        (((-1 / u M) * Q⁻¹ ^ N) *
          ((-a * q) * Q⁻¹ ^ N))) Q (2 * N + 1) ≠ 0 := by
    rw [hparamBalanceDE]
    exact hbalanceDEM
  have htermM' : Upstream.finiteQPoch
      ((((-1 / u M) * Q⁻¹ ^ N) *
        ((-a * q) * Q⁻¹ ^ N) * Q⁻¹ ^ (2 * N)) /
        (S * Q⁻¹ ^ (2 * N))) Q (2 * N) ≠ 0 := by
    rw [hparamTerminating]
    exact htermM
  unfold SpecializedWatsonRegularAt
  dsimp only
  refine
    { scalars := ⟨hs, hQ0, hb, hc, ?_, he, h1s⟩
      qN := hqN
      aq2N1 := hsq2N1
      upperN := ⟨hbN, hcN, ?_, heN⟩
      lowerN := ⟨hlowerB, hlowerC, ?_, hlowerE⟩
      balanceN1 := ⟨hbalanceBC, ?_⟩
      terminatingFourN := ?_ }
  · exact mul_ne_zero
      (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (hu0 M))
      (pow_ne_zero N (inv_ne_zero hQ0))
  · exact hdM'
  · exact hlowerDM'
  · exact hbalanceDEM'
  · exact htermM'

/-- The canonical path is nonzero and tends to zero on the punctured base
disk. -/
theorem canonicalTauPath_eventually
    {q : ℂ} (hq : q ≠ 0) (hqn : ‖q‖ < 1) :
    Tendsto (fun M : ℕ => (q ^ 2) ^ (M + 1)) atTop (nhds 0) ∧
      (∀ M : ℕ, (q ^ 2) ^ (M + 1) ≠ 0) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  exact ⟨(tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1),
    fun M => pow_ne_zero _ (pow_ne_zero 2 hq)⟩

/-- Fixed-radius Entry 3.4.2 Watson identity at the homogeneous endpoint,
with both endpoint and punctured regularity derived from the same two-sided
product package. -/
theorem finiteWatsonHomogeneousIdentity_zero_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    finiteHomogeneousEightPhiSum a q 0 N =
      centeredHomogeneousPrefactor a q 0 N *
        finiteHomogeneousFourPhiSum a q 0 N := by
  obtain ⟨hu, hu0⟩ := canonicalTauPath_eventually hq hqn
  have hwatson := eventually_specializedWatsonRegularAt
    ha hq hqn hprod N
  have hregular : ∀ᶠ M in atTop,
      (q ^ 2) ^ (M + 1) ≠ 0 ∧
        SpecializedWatsonRegularAt a q N ((q ^ 2) ^ (M + 1)) := by
    filter_upwards [hwatson] with M hM
    exact ⟨hu0 M, hM⟩
  exact finiteWatsonHomogeneousIdentity_zero_of_endpoint_regular
    a q N (fun M => (q ^ 2) ^ (M + 1)) ha hq
    (finiteHomogeneousEndpointRegular_of_products ha hq hqn hprod N)
    hu hregular

end RNotes.PartII.Chapter03.Entry_3_4_2


