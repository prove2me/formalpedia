-- Prove2me | Definitions.hex_ff.hex_a2.Def_RNotes_PartII_Chapter03_Entry_3_6_6_WatsonI
-- name    : RNotes_PartII_Chapter03_Entry_3_6_6_WatsonI
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:14.418722+00:00
-- url     : https://prove2.me/theorems/ffa2e426-9fe4-59f7-b27f-bf84ff588f2b
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_6_WatsonI
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_6_WatsonI` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_6_WatsonI of the rnote repository at ff7e780a.

import Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The `c=i` Watson specialization for Entry 3.6.6

Part I, Entry 12.2.1 with source parameter `c=i` uses Watson parameters

```text
  Q=r^2, b=i*a, c=-i, d=1/t, e=r.
```

At `a=1,t=0` its transformed `4phi3` side is the unilateral series needed
in (3.6.10).  The continued `8phi7` side is `(1+i)` times the symmetric
finite cutoff of the corresponding bilateral partial fraction.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_6.WatsonI

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open Filter Topology
open scoped BigOperators

noncomputable def extendedEightTerm
    (r a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := r ^ 2
  Watson.vwpContinuation a Q k *
    ((Upstream.finiteQPoch (Complex.I * a) Q k *
        Upstream.finiteQPoch (-Complex.I) Q k *
        scaledInverseParameterDeformation Q 1 t k *
        Upstream.finiteQPoch r Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ N) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch (-Complex.I * Q) Q k *
        Upstream.finiteQPoch (Complex.I * a * Q) Q k *
        Upstream.finiteQPoch (a * Q * t) Q k *
        Upstream.finiteQPoch (a * r) Q k *
        Upstream.finiteQPoch (a * Q ^ (N + 1)) Q k)) *
    (a * r ^ (2 * N + 3)) ^ k

noncomputable def extendedEightSum
    (r a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedEightTerm r a t N k

noncomputable def specializedFourTerm
    (r a t : ℂ) (N k : ℕ) : ℂ :=
  watsonHomogeneousFourPhiTerm
    a (r ^ 2) (Complex.I * a) (-Complex.I) r t N k

noncomputable def specializedFourSum
    (r a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), specializedFourTerm r a t N k

noncomputable def specializedPrefactor
    (r a t : ℂ) (N : ℕ) : ℂ :=
  watsonHomogeneousPrefactor a (r ^ 2) r t N

noncomputable def extendedEightDenominator
    (r a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := r ^ 2
  Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch (-Complex.I * Q) Q k *
    Upstream.finiteQPoch (Complex.I * a * Q) Q k *
    Upstream.finiteQPoch (a * Q * t) Q k *
    Upstream.finiteQPoch (a * r) Q k *
    Upstream.finiteQPoch (a * Q ^ (N + 1)) Q k

theorem norm_sq_lt_one (r : ℂ) (hr : ‖r‖ < 1) :
    ‖r ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)

theorem extendedEightDenominator_endpoint_ne_zero
    (r : ℂ) (hr : ‖r‖ < 1) (N k : ℕ) :
    extendedEightDenominator r 1 0 N k ≠ 0 := by
  let Q := r ^ 2
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one r hr
  have hEuler := finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ k
  have hminusI := finiteQPoch_ne_zero_of_norm_lt_one
    (-Complex.I * Q) Q (by simpa [norm_mul]) hQ k
  have hplusI := finiteQPoch_ne_zero_of_norm_lt_one
    (Complex.I * Q) Q (by simpa [norm_mul]) hQ k
  have hrPoch := finiteQPoch_ne_zero_of_norm_lt_one r Q hr hQ k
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
          (mul_ne_zero hEuler hminusI) hplusI) hzero) hrPoch) htail

theorem specializedFourDenominator_endpoint_ne_zero
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N k : ℕ) :
    watsonHomogeneousFourPhiDenominator
      1 (r ^ 2) Complex.I (-Complex.I) r 0 N k ≠ 0 := by
  let Q := r ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hr0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one r hr
  have hEuler := finiteEulerPochhammer_ne_zero Q hQ k
  have hminusI := finiteQPoch_ne_zero_of_norm_lt_one
    (-Complex.I * Q) Q (by simpa [norm_mul]) hQ k
  have hplusI := finiteQPoch_ne_zero_of_norm_lt_one
    (Complex.I * Q) Q (by simpa [norm_mul]) hQ k
  have hC : r * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hr0 (pow_ne_zero N (inv_ne_zero hQ0))
  have hdeform :
      scaledInverseParameterDeformation Q (r * Q⁻¹ ^ N) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hQ0)
  unfold watsonHomogeneousFourPhiDenominator
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hEuler
  simp only [one_mul, mul_one, div_one]
  have hb : Q / Complex.I = -Complex.I * Q := by
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  have hc : Q / -Complex.I = Complex.I * Q := by
    rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
    ring
  dsimp only [Q] at hb hc
  rw [hb, hc]
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero hhammer hminusI) hplusI)
  simpa only [Q, div_one] using hdeform

theorem specializedPrefactorDenominator_endpoint_ne_zero
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    watsonHomogeneousPrefactorDenominator 1 (r ^ 2) r 0 N ≠ 0 :=
  Watson.specializedPrefactorDenominator_endpoint_ne_zero r hr0 hr N

theorem continuousAt_extendedEightTerm_endpointPath
    (r : ℂ) (hr : ‖r‖ < 1) (N k : ℕ) :
    ContinuousAt (fun u : ℂ => extendedEightTerm r (1 + u) u N k) 0 := by
  have hden := extendedEightDenominator_endpoint_ne_zero r hr N k
  unfold extendedEightTerm
  dsimp only
  fun_prop (disch := simpa [extendedEightDenominator] using hden)

theorem continuousAt_specializedFourTerm_endpointPath
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N k : ℕ) :
    ContinuousAt
      (fun u : ℂ => specializedFourTerm r (1 + u) u N k) 0 := by
  have hden := specializedFourDenominator_endpoint_ne_zero r hr0 hr N k
  unfold specializedFourTerm watsonHomogeneousFourPhiTerm
  fun_prop (disch := simpa [watsonHomogeneousFourPhiDenominator] using hden)

theorem continuousAt_specializedPrefactor_endpointPath
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun u : ℂ => specializedPrefactor r (1 + u) u N) 0 := by
  have hden := specializedPrefactorDenominator_endpoint_ne_zero r hr0 hr N
  unfold specializedPrefactor watsonHomogeneousPrefactor
  fun_prop (disch := simpa [watsonHomogeneousPrefactorDenominator] using hden)

theorem continuousAt_extendedEightSum_endpointPath
    (r : ℂ) (hr : ‖r‖ < 1) (N : ℕ) :
    ContinuousAt (fun u : ℂ => extendedEightSum r (1 + u) u N) 0 := by
  unfold extendedEightSum
  apply continuousAt_finset_sum
  intro k hk
  exact continuousAt_extendedEightTerm_endpointPath r hr N k

theorem continuousAt_specializedFourSum_endpointPath
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    ContinuousAt (fun u : ℂ => specializedFourSum r (1 + u) u N) 0 := by
  unfold specializedFourSum
  apply continuousAt_finset_sum
  intro k hk
  exact continuousAt_specializedFourTerm_endpointPath r hr0 hr N k

theorem extendedEightTerm_eq_homogeneous
    (r a t : ℂ) (N k : ℕ) (hr : r ≠ 0) (ha : a ≠ 0)
    (h1a : 1 - a ≠ 0) :
    extendedEightTerm r a t N k =
      watsonHomogeneousEightPhiTerm
        a (r ^ 2) (Complex.I * a) (-Complex.I) r t N k := by
  rw [← Watson.extendedHomogeneousEightPhiTerm_eq_homogeneous
    a (r ^ 2) (Complex.I * a) (-Complex.I) r t N k h1a]
  unfold extendedEightTerm Watson.extendedHomogeneousEightPhiTerm
  dsimp only
  have harg :
      a ^ 2 * (r ^ 2) ^ (N + 2) /
          ((Complex.I * a) * (-Complex.I) * r) =
        a * r ^ (2 * N + 3) := by
    field_simp [ha, hr]
    simp [Complex.I_sq]
    ring
  rw [harg]
  have hb : a * r ^ 2 / (Complex.I * a) = -Complex.I * r ^ 2 := by
    field_simp [ha]
    rw [Complex.I_sq]
    ring
  have hc : a * r ^ 2 / (-Complex.I) = Complex.I * a * r ^ 2 := by
    rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
    ring
  have he : a * r ^ 2 / r = a * r := by
    field_simp [hr]
  rw [hb, hc, he]

theorem extendedEightSum_eq_homogeneous
    (r a t : ℂ) (N : ℕ) (hr : r ≠ 0) (ha : a ≠ 0)
    (h1a : 1 - a ≠ 0) :
    extendedEightSum r a t N =
      ∑ k ∈ Finset.range (N + 1),
        watsonHomogeneousEightPhiTerm
          a (r ^ 2) (Complex.I * a) (-Complex.I) r t N k := by
  apply Finset.sum_congr rfl
  intro k hk
  exact extendedEightTerm_eq_homogeneous r a t N k hr ha h1a

def SpecializedRegularAt (r a t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular
    a (r ^ 2) (Complex.I * a) (-Complex.I) (1 / t) r N

theorem extendedFiniteIdentity_of_regular
    (r a t : ℂ) (N : ℕ)
    (hr : r ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0)
    (h1a : 1 - a ≠ 0)
    (hreg : SpecializedRegularAt r a t N) :
    extendedEightSum r a t N =
      specializedPrefactor r a t N * specializedFourSum r a t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    a (r ^ 2) (Complex.I * a) (-Complex.I) (1 / t) r N hreg
  calc
    extendedEightSum r a t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonHomogeneousEightPhiTerm
            a (r ^ 2) (Complex.I * a) (-Complex.I) r t N k :=
      extendedEightSum_eq_homogeneous r a t N hr ha h1a
    _ = ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            a (r ^ 2) (Complex.I * a) (-Complex.I) (1 / t) r N k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (watsonStandardEightPhiTerm_eq_homogeneous
        a (r ^ 2) (Complex.I * a) (-Complex.I) r t N k
        (mul_ne_zero (by simp) ha) (by simp) hr ht).symm
    _ = watsonStandardPrefactor a (r ^ 2) (1 / t) r N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            a (r ^ 2) (Complex.I * a) (-Complex.I) (1 / t) r N k :=
      hwatson
    _ = specializedPrefactor r a t N * specializedFourSum r a t N := by
      rw [watsonStandardPrefactor_eq_homogeneous a (r ^ 2) r t N hr ht]
      unfold specializedPrefactor specializedFourSum specializedFourTerm
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact watsonStandardFourPhiTerm_eq_homogeneous
        a (r ^ 2) (Complex.I * a) (-Complex.I) r t N k ha ht

theorem extendedFiniteIdentity_endpoint_of_eventually_regular
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ)
    (u : ℕ → ℂ) (hu : Tendsto u atTop (nhds 0))
    (hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ 1 + u M ≠ 0 ∧
        SpecializedRegularAt r (1 + u M) (u M) N) :
    extendedEightSum r 1 0 N =
      specializedPrefactor r 1 0 N * specializedFourSum r 1 0 N := by
  have heq : ∀ᶠ M in atTop,
      extendedEightSum r (1 + u M) (u M) N =
        specializedPrefactor r (1 + u M) (u M) N *
          specializedFourSum r (1 + u M) (u M) N := by
    filter_upwards [hregular] with M hM
    have h1a : 1 - (1 + u M) ≠ 0 := by
      simpa using neg_ne_zero.mpr hM.1
    exact extendedFiniteIdentity_of_regular
      r (1 + u M) (u M) N hr0 hM.2.1 hM.1 h1a hM.2.2
  have hleft :=
    (continuousAt_extendedEightSum_endpointPath r hr N).tendsto.comp hu
  have hpref :=
    (continuousAt_specializedPrefactor_endpointPath r hr0 hr N).tendsto.comp hu
  have hfour :=
    (continuousAt_specializedFourSum_endpointPath r hr0 hr N).tendsto.comp hu
  have hleft' : Tendsto
      (fun M => extendedEightSum r (1 + u M) (u M) N)
      atTop (nhds (extendedEightSum r 1 0 N)) := by first | exact hleft | (have hsimpa_aux := hleft; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hleft; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hleft
  have hright' : Tendsto
      (fun M => specializedPrefactor r (1 + u M) (u M) N *
        specializedFourSum r (1 + u M) (u M) N)
      atTop (nhds (specializedPrefactor r 1 0 N *
        specializedFourSum r 1 0 N)) := by
    simpa using hpref.mul hfour
  exact tendsto_nhds_unique hleft'
    (hright'.congr' (heq.mono fun _ h => h.symm))

theorem finiteQPoch_unit_ne_zero
    (z Q : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (hQ : ‖Q‖ < 1) (k : ℕ) :
    Upstream.finiteQPoch z Q k ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro j
  rw [qPochhammerFactor]
  cases j with
  | zero => simpa using sub_ne_zero.mpr (Ne.symm hz1)
  | succ j =>
      apply sub_ne_zero.mpr
      intro heq
      have hnorm := congrArg norm heq
      rw [norm_mul, hz, one_mul, norm_pow, norm_one] at hnorm
      have hlt : ‖Q‖ ^ (j + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
      rw [← hnorm] at hlt
      exact (lt_irrefl 1) hlt

theorem eventually_specializedRegularAt_canonical
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt r
        (1 + (r ^ 2) ^ (M + 1)) ((r ^ 2) ^ (M + 1)) N := by
  let Q : ℂ := r ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  let a : ℕ → ℂ := fun M => 1 + u M
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hr0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one r hr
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
  have hI1 : Complex.I ≠ 1 := by
    intro heq
    have hreal := congrArg Complex.re heq
    norm_num at hreal
  have hnegI1 : -Complex.I ≠ 1 := by
    intro heq
    have hreal := congrArg Complex.re heq
    norm_num at hreal
  have hI : Upstream.finiteQPoch Complex.I Q N ≠ 0 :=
    finiteQPoch_unit_ne_zero Complex.I Q (by simp) hI1 hQ N
  have hnegI : Upstream.finiteQPoch (-Complex.I) Q N ≠ 0 :=
    finiteQPoch_unit_ne_zero (-Complex.I) Q (by simp) hnegI1 hQ N
  have hminusIQ : Upstream.finiteQPoch (-Complex.I * Q) Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q (by simpa [norm_mul]) hQ N
  have hrPoch : Upstream.finiteQPoch r Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one r Q hr hQ N
  have hzeroN : Upstream.finiteQPoch (0 : ℂ) Q N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hzeroN1 : Upstream.finiteQPoch (0 : ℂ) Q (N + 1) ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have haqT : Tendsto (fun M => a M * Q) atTop (nhds Q) := by
    simpa using ha.mul_const Q
  have hbT : Tendsto (fun M => Complex.I * a M) atTop (nhds Complex.I) := by
    simpa using tendsto_const_nhds.mul ha
  have hcLowerT : Tendsto (fun M => Complex.I * a M * Q)
      atTop (nhds (Complex.I * Q)) := by
    simpa using (tendsto_const_nhds.mul ha).mul_const Q
  have hdLowerT : Tendsto (fun M => a M * Q * u M) atTop (nhds 0) := by
    simpa using (ha.mul_const Q).mul hu
  have heLowerT : Tendsto (fun M => a M * r) atTop (nhds r) := by
    simpa using ha.mul_const r
  have hbalanceDET : Tendsto (fun M => a M * r * u M)
      atTop (nhds 0) := by
    simpa using (ha.mul_const r).mul hu
  have haqEvent := Watson.eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := 2 * N + 1) haqT hAQ
  have hbEvent := Watson.eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hbT hI
  have hdEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q 1 1 hQ0 one_ne_zero one_ne_zero N
  have hcLowerEvent := Watson.eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hcLowerT
      (finiteQPoch_ne_zero_of_norm_lt_one _ Q (by simpa [norm_mul]) hQ N)
  have hdLowerEvent := Watson.eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hdLowerT hzeroN
  have heLowerEvent := Watson.eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) heLowerT hrPoch
  have hbalanceDEEvent := Watson.eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N + 1) hbalanceDET hzeroN1
  have hC : r * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hr0 (pow_ne_zero N (inv_ne_zero hQ0))
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hv hv0 Q (r * Q⁻¹ ^ N) 1 hQ0 hC one_ne_zero N
  filter_upwards [haqEvent, hbEvent, hdEvent, hcLowerEvent,
    hdLowerEvent, heLowerEvent, hbalanceDEEvent, htermEvent] with
    M haqM hbM hdM hcLowerM hdLowerM heLowerM hbalanceDEM htermM
  have hupperD : Upstream.finiteQPoch (1 / u M) Q N ≠ 0 := by
    simpa using hdM
  have hlowerB : Upstream.finiteQPoch
      (a M * Q / (Complex.I * a M)) Q N ≠ 0 := by
    have hparam : a M * Q / (Complex.I * a M) = -Complex.I * Q := by
      field_simp [ha0 M]
      rw [Complex.I_sq]
      ring
    rw [hparam]
    exact hminusIQ
  have hlowerC : Upstream.finiteQPoch
      (a M * Q / (-Complex.I)) Q N ≠ 0 := by
    have hparam : a M * Q / (-Complex.I) = Complex.I * a M * Q := by
      rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
      ring
    rw [hparam]
    exact hcLowerM
  have hlowerD : Upstream.finiteQPoch
      (a M * Q / (1 / u M)) Q N ≠ 0 := by
    have hparam : a M * Q / (1 / u M) = a M * Q * u M := by
      field_simp [hu0 M]
    rw [hparam]
    exact hdLowerM
  have hlowerE : Upstream.finiteQPoch (a M * Q / r) Q N ≠ 0 := by
    have hparam : a M * Q / r = a M * r := by
      dsimp [Q]
      field_simp [hr0]
    rw [hparam]
    exact heLowerM
  have hbalanceBC : Upstream.finiteQPoch
      (a M * Q / ((Complex.I * a M) * (-Complex.I))) Q (N + 1) ≠ 0 := by
    have hparam : a M * Q / ((Complex.I * a M) * (-Complex.I)) = Q := by
      field_simp [ha0 M]
      rw [Complex.I_sq]
    rw [hparam]
    exact finiteEulerPochhammer_ne_zero Q hQ (N + 1)
  have hbalanceDE : Upstream.finiteQPoch
      (a M * Q / ((1 / u M) * r)) Q (N + 1) ≠ 0 := by
    have hparam : a M * Q / ((1 / u M) * r) = a M * r * u M := by
      dsimp [Q]
      field_simp [hr0, hu0 M]
    rw [hparam]
    exact hbalanceDEM
  have hterminating : Upstream.finiteQPoch
      ((1 / u M) * r * Q⁻¹ ^ N / a M) Q N ≠ 0 := by
    have hparam :
        (1 / u M) * r * Q⁻¹ ^ N / a M =
          (r * Q⁻¹ ^ N) / (1 * (a M * u M)) := by
      field_simp [ha0 M, hu0 M]
    rw [hparam]
    exact htermM
  have h1aM : 1 - a M ≠ 0 := by
    dsimp [a]
    simpa using neg_ne_zero.mpr (hu0 M)
  unfold SpecializedRegularAt
  refine
    { scalars := ⟨ha0 M, hQ0, mul_ne_zero (by simp) (ha0 M), by simp,
        div_ne_zero one_ne_zero (hu0 M), hr0, h1aM⟩
      qN := hqN
      aq2N1 := haqM
      upperN := ⟨hbM, hnegI, hupperD, hrPoch⟩
      lowerN := ⟨hlowerB, hlowerC, hlowerD, hlowerE⟩
      balanceN1 := ⟨hbalanceBC, hbalanceDE⟩
      terminatingFourN := hterminating }

theorem extendedFiniteIdentity_endpoint
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    extendedEightSum r 1 0 N =
      specializedPrefactor r 1 0 N * specializedFourSum r 1 0 N := by
  let u : ℕ → ℂ := fun M => (r ^ 2) ^ (M + 1)
  obtain ⟨hu, hu0⟩ := canonicalTauPath_eventually hr0 hr
  have hreg := eventually_specializedRegularAt_canonical r hr0 hr N
  have ha0 : ∀ M, 1 + u M ≠ 0 := by
    intro M hzero
    have hQ : ‖r ^ 2‖ < 1 := norm_sq_lt_one r hr
    have huNorm : ‖u M‖ < 1 := by
      dsimp [u]
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (r ^ 2)) hQ (by omega)
    have huEq : u M = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm huEq
    rw [norm_neg, norm_one] at hnorm
    linarith
  have hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ 1 + u M ≠ 0 ∧
        SpecializedRegularAt r (1 + u M) (u M) N := by
    filter_upwards [hreg] with M hM
    exact ⟨hu0 M, ha0 M, hM⟩
  exact extendedFiniteIdentity_endpoint_of_eventually_regular
    r hr0 hr N u hu hregular

noncomputable def endpointFourTerm (r : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPoch ((r ^ 2)⁻¹ ^ N) (r ^ 2) k *
      Upstream.finiteQPoch r (r ^ 2) k /
      (Upstream.finiteQPoch (-Complex.I * r ^ 2) (r ^ 2) k *
        Upstream.finiteQPoch (Complex.I * r ^ 2) (r ^ 2) k) *
    r ^ ((2 * N + 1) * k)

noncomputable def finiteUnilateralTerm (r : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (r ^ 2) (r ^ 2) N /
      Upstream.finiteQPoch (r ^ 2) (r ^ 2) (N - k)) *
    ((-1 : ℂ) ^ k * Upstream.finiteQPoch r (r ^ 2) k * r ^ (k ^ 2) /
      Upstream.finiteQPoch (-r ^ 4) (r ^ 4) k)

theorem specializedFourTerm_endpoint_eq
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N k : ℕ) :
    specializedFourTerm r 1 0 N k = endpointFourTerm r N k := by
  let Q : ℂ := r ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hr0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one r hr
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hminusI : Upstream.finiteQPoch (-Complex.I * Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q (by simpa [norm_mul]) hQ k
  have hplusI : Upstream.finiteQPoch (Complex.I * Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q (by simpa [norm_mul]) hQ k
  have hC : r * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hr0 (pow_ne_zero N (inv_ne_zero hQ0))
  have htri : Q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hQ0
  unfold specializedFourTerm watsonHomogeneousFourPhiTerm endpointFourTerm
  rw [scaledInverseParameterDeformation_at_zero,
    scaledInverseParameterDeformation_at_zero]
  simp only [one_mul, mul_one, div_one]
  have hb : Q / Complex.I = -Complex.I * Q := by
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  have hc : Q / -Complex.I = Complex.I * Q := by
    rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
    ring
  dsimp only [Q] at hb hc
  rw [hb, hc]
  have hpower :
      (-1 : ℂ) ^ k * Q ^ k =
        (-(r * Q⁻¹ ^ N)) ^ k * r ^ ((2 * N + 1) * k) := by
    have hneg : -(r * Q⁻¹ ^ N) = (-1 : ℂ) * (r * Q⁻¹ ^ N) := by
      ring
    have hrexp : r ^ ((2 * N + 1) * k) = r ^ k * Q ^ (N * k) := by
      calc
        r ^ ((2 * N + 1) * k) = r ^ (k + 2 * (N * k)) := by
          congr 1
          ring
        _ = r ^ k * r ^ (2 * (N * k)) := by rw [pow_add]
        _ = r ^ k * Q ^ (N * k) := by
          rw [show r ^ (2 * (N * k)) = (r ^ 2) ^ (N * k) by
            rw [← pow_mul]]
    have hcancel : (Q⁻¹ ^ N) ^ k * Q ^ (N * k) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hQ0, one_pow]
    rw [hneg, mul_pow, mul_pow, hrexp]
    symm
    calc
      (-1 : ℂ) ^ k * (r ^ k * (Q⁻¹ ^ N) ^ k) *
          (r ^ k * Q ^ (N * k)) =
        (-1 : ℂ) ^ k * Q ^ k *
          ((Q⁻¹ ^ N) ^ k * Q ^ (N * k)) := by
            dsimp [Q]
            ring
      _ = (-1 : ℂ) ^ k * Q ^ k := by rw [hcancel, mul_one]
  have hratio :
      (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
          ((-(r * Q⁻¹ ^ N)) ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
        r ^ ((2 * N + 1) * k) := by
    have hnegC : (-(r * Q⁻¹ ^ N)) ^ k ≠ 0 :=
      pow_ne_zero k (neg_ne_zero.mpr hC)
    calc
      _ = ((-1 : ℂ) ^ k * Q ^ k) / (-(r * Q⁻¹ ^ N)) ^ k := by
        field_simp [htri, hnegC]
      _ = _ := (div_eq_iff hnegC).2 (by
        simpa [mul_comm] using hpower)
  have hbc : Q / (Complex.I * (-Complex.I)) = Q := by
    rw [show Complex.I * (-Complex.I) = 1 by
      rw [mul_neg]
      calc
        -(Complex.I * Complex.I) = -(Complex.I ^ 2) := by rw [pow_two]
        _ = -(-1) := by rw [Complex.I_sq]
        _ = 1 := by ring]
    simp
  have hQhammerEq :
      Upstream.finiteQPoch Q Q k = Upstream.finiteQPochhammer Q k := by
    simpa only using RNotesQseries.qPoch_q_eq_qPochhammer Q k
  rw [hbc, hQhammerEq]
  have hT : (-(r * Q⁻¹ ^ N)) ^ k * Q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC)) htri
  have halg (P A H D₁ D₂ S T X : ℂ)
      (hH : H ≠ 0) (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hT : T ≠ 0) :
      P * S * A * H / (H * D₁ * D₂ * T) * X =
        (P * A / (D₁ * D₂)) * (S / T * X) := by
    field_simp [hH, hD₁, hD₂, hT]
  calc
    _ = (Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
            Upstream.finiteQPoch r Q k /
            (Upstream.finiteQPoch (-Complex.I * Q) Q k *
              Upstream.finiteQPoch (Complex.I * Q) Q k)) *
          (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
            ((-(r * Q⁻¹ ^ N)) ^ k * Q ^ Nat.choose k 2) * Q ^ k) := by
      exact halg _ _ _ _ _ _ _ _ hhammer hminusI hplusI hT
    _ = _ := by rw [hratio]

theorem finiteLowerPair (r : ℂ) (k : ℕ) :
    Upstream.finiteQPoch (-Complex.I * r ^ 2) (r ^ 2) k *
        Upstream.finiteQPoch (Complex.I * r ^ 2) (r ^ 2) k =
      Upstream.finiteQPoch (-r ^ 4) (r ^ 4) k := by
  have h := RNotes.PartII.Chapter01.Entry_1_4_6.finitePoch_mul_neg
    (Complex.I * r ^ 2) (r ^ 2) k
  have hparameter : (Complex.I * r ^ 2) ^ 2 = -r ^ 4 := by
    rw [mul_pow, Complex.I_sq]
    ring
  have hbase : (r ^ 2) ^ 2 = r ^ 4 := by ring
  rw [hparameter, hbase] at h
  rw [mul_comm]
  simpa [neg_mul] using h

theorem endpointFourTerm_eq_finiteUnilateralTerm
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm r N k = finiteUnilateralTerm r N k := by
  let Q : ℂ := r ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hr0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one r hr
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
      Q ^ Nat.choose k 2 * r ^ ((2 * N + 1) * k) / Q ^ (N * k) =
        r ^ (k ^ 2) := by
    have hsplit : r ^ ((2 * N + 1) * k) = r ^ k * Q ^ (N * k) := by
      calc
        r ^ ((2 * N + 1) * k) = r ^ (k + 2 * (N * k)) := by
          congr 1
          ring
        _ = r ^ k * r ^ (2 * (N * k)) := by rw [pow_add]
        _ = r ^ k * Q ^ (N * k) := by
          rw [show r ^ (2 * (N * k)) = (r ^ 2) ^ (N * k) by
            rw [← pow_mul]]
    have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
      RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    have htriangular : Q ^ Nat.choose k 2 * r ^ k = r ^ (k ^ 2) := by
      dsimp [Q]
      rw [show (r ^ 2) ^ Nat.choose k 2 = r ^ (2 * Nat.choose k 2) by
        rw [← pow_mul]]
      rw [← pow_add, hchoose]
    rw [hsplit]
    calc
      Q ^ Nat.choose k 2 * (r ^ k * Q ^ (N * k)) / Q ^ (N * k) =
          Q ^ Nat.choose k 2 * r ^ k := by field_simp [hQNk]
      _ = r ^ (k ^ 2) := htriangular
  unfold endpointFourTerm finiteUnilateralTerm
  rw [hsolve, finiteLowerPair]
  have hpair : Upstream.finiteQPoch (-r ^ 4) (r ^ 4) k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-r ^ 4) (r ^ 4)
      (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num))
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)) k
  have hrPoch : Upstream.finiteQPoch r Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one r Q hr hQ k
  calc
    _ = (Upstream.finiteQPoch Q Q N / Upstream.finiteQPoch Q Q (N - k)) *
        ((-1 : ℂ) ^ k * Upstream.finiteQPoch r Q k *
          (Q ^ Nat.choose k 2 * r ^ ((2 * N + 1) * k) /
            Q ^ (N * k)) /
          Upstream.finiteQPoch (-r ^ 4) (r ^ 4) k) := by
      dsimp only [Q] at hQNk hNmK hpair hrPoch ⊢
      field_simp [hQNk, hNmK, hpair, hrPoch]
    _ = _ := by rw [hexponent]

noncomputable def endpointEightPositiveTerm (r : ℂ) (N k : ℕ) : ℂ :=
  2 * ((-1 : ℂ) ^ k *
      Upstream.finiteQPoch ((r ^ 2)⁻¹ ^ N) (r ^ 2) k *
      (r ^ 2) ^ Nat.choose k 2 * r ^ ((2 * N + 3) * k) *
      (1 + (r ^ 2) ^ k) /
    ((1 + (r ^ 2) ^ (2 * k)) *
      Upstream.finiteQPoch ((r ^ 2) ^ (N + 1)) (r ^ 2) k))

noncomputable def finiteBilateralPairTerm (r : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (r ^ 2) (r ^ 2) N ^ 2 /
      (Upstream.finiteQPoch (r ^ 2) (r ^ 2) (N - k) *
        Upstream.finiteQPoch (r ^ 2) (r ^ 2) (N + k))) *
    r ^ (2 * k ^ 2 + k) * (1 + (r ^ 2) ^ k) /
      (1 + (r ^ 2) ^ (2 * k))

@[simp] theorem extendedEightTerm_endpoint_zero (r : ℂ) (N : ℕ) :
    extendedEightTerm r 1 0 N 0 = 1 := by
  simp [extendedEightTerm, Watson.vwpContinuation,
    scaledInverseParameterDeformation, Upstream.finiteQPoch]

theorem finiteUpperPair (Q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch Complex.I Q m *
        Upstream.finiteQPoch (-Complex.I) Q m =
      Upstream.finiteQPoch (-1) (Q ^ 2) m := by
  have h := RNotes.PartII.Chapter01.Entry_1_4_6.finitePoch_mul_neg
    Complex.I Q m
  rw [Complex.I_sq] at h
  exact h

theorem extendedEightTerm_endpoint_succ_eq
    (r : ℂ) (hr : ‖r‖ < 1) (N k : ℕ) :
    extendedEightTerm r 1 0 N (k + 1) =
      endpointEightPositiveTerm r N (k + 1) := by
  let Q : ℂ := r ^ 2
  let m : ℕ := k + 1
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one r hr
  have hQprev : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hpairPrev : Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) k ≠ 0 := by
    have hQ2 : ‖Q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
    exact finiteQPoch_ne_zero_of_norm_lt_one (-Q ^ 2) (Q ^ 2)
      (by simpa using hQ2) hQ2 k
  have hrPoch : Upstream.finiteQPoch r Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one r Q hr hQ m
  have htailNorm : ‖Q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail : Upstream.finiteQPoch (Q ^ (N + 1)) Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q htailNorm hQ m
  have hm : 0 < m := by
    dsimp [m]
    omega
  have hminus : 1 - Q ^ m ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hlt := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.ne_of_gt hm)
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_one] at hnorm
    linarith
  have hplusTwo : 1 + Q ^ (2 * m) ≠ 0 := by
    intro hzero
    have heq : Q ^ (2 * m) = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_neg, norm_one] at hnorm
    have hlt : ‖Q‖ ^ (2 * m) < 1 :=
      pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
    rw [hnorm] at hlt
    exact (lt_irrefl 1) hlt
  have hQsucc : Upstream.finiteQPoch Q Q m =
      Upstream.finiteQPoch Q Q k * (1 - Q ^ m) := by
    dsimp [m]
    rw [pow_succ]
    ring
  have hpairSucc : Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) m =
      Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) k *
        (1 + Q ^ (2 * m)) := by
    calc
      Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) m =
          Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) k *
            (1 - (-Q ^ 2) * (Q ^ 2) ^ k) := by
        simpa [m] using Upstream.finiteQPoch_succ (-Q ^ 2) (Q ^ 2) k
      _ = Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) k *
          (1 + Q ^ (2 * m)) := by
        congr 1
        dsimp [m]
        rw [pow_succ]
        ring
  have hupper :
      Upstream.finiteQPoch Complex.I Q m *
          Upstream.finiteQPoch (-Complex.I) Q m =
        2 * Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) k := by
    rw [finiteUpperPair, Watson.finitePoch_neg_one_succ]
  have hlower :
      Upstream.finiteQPoch (-Complex.I * Q) Q m *
          Upstream.finiteQPoch (Complex.I * Q) Q m =
        Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) m := by
    have h := RNotes.PartII.Chapter01.Entry_1_4_6.finitePoch_mul_neg
      (Complex.I * Q) Q m
    have hparameter : (Complex.I * Q) ^ 2 = -Q ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hparameter] at h
    rw [mul_comm]
    simpa [neg_mul] using h
  have hdenPair :
      Upstream.finiteQPoch Q Q m *
          Upstream.finiteQPoch (-Complex.I * Q) Q m *
          Upstream.finiteQPoch (Complex.I * Q) Q m =
        Upstream.finiteQPoch Q Q m *
          Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) m := by
    rw [mul_assoc, hlower]
  have hzeroPoch : Upstream.finiteQPoch (0 : ℂ) Q m = 1 := by
    simp [Upstream.finiteQPoch]
  unfold extendedEightTerm endpointEightPositiveTerm
  dsimp only [Q, m]
  rw [scaledInverseParameterDeformation_at_zero]
  simp only [one_mul, mul_one, mul_zero]
  rw [show Upstream.finiteQPoch Complex.I (r ^ 2) (k + 1) *
      Upstream.finiteQPoch (-Complex.I) (r ^ 2) (k + 1) =
        2 * Upstream.finiteQPoch (-(r ^ 2) ^ 2) ((r ^ 2) ^ 2) k by
      simpa only [Q, m] using hupper]
  rw [show Upstream.finiteQPoch (r ^ 2) (r ^ 2) (k + 1) *
      Upstream.finiteQPoch (-Complex.I * r ^ 2) (r ^ 2) (k + 1) *
      Upstream.finiteQPoch (Complex.I * r ^ 2) (r ^ 2) (k + 1) =
        Upstream.finiteQPoch (r ^ 2) (r ^ 2) (k + 1) *
          Upstream.finiteQPoch (-(r ^ 2) ^ 2) ((r ^ 2) ^ 2) (k + 1) by
      simpa only [Q, m] using hdenPair]
  rw [show Upstream.finiteQPoch (r ^ 2) (r ^ 2) (k + 1) =
      Upstream.finiteQPoch (r ^ 2) (r ^ 2) k *
        (1 - (r ^ 2) ^ (k + 1)) by simpa only [Q, m] using hQsucc]
  rw [show Upstream.finiteQPoch (-(r ^ 2) ^ 2) ((r ^ 2) ^ 2) (k + 1) =
      Upstream.finiteQPoch (-(r ^ 2) ^ 2) ((r ^ 2) ^ 2) k *
        (1 + (r ^ 2) ^ (2 * (k + 1))) by
      simpa only [Q, m] using hpairSucc]
  rw [show Upstream.finiteQPoch (0 : ℂ) (r ^ 2) (k + 1) = 1 by
    simpa only [Q, m] using hzeroPoch]
  simp only [mul_one]
  have hfactor : 1 - Q ^ (2 * m) =
      (1 - Q ^ m) * (1 + Q ^ m) := by
    rw [show 2 * m = m * 2 by omega, pow_mul]
    ring
  have hfactor' : 1 - (r ^ 2) ^ (2 * (k + 1)) =
      (1 - (r ^ 2) ^ (k + 1)) * (1 + (r ^ 2) ^ (k + 1)) := by
    simpa only [Q, m] using hfactor
  simp only [Watson.vwpContinuation]
  simp only [one_mul]
  rw [hfactor']
  rw [← pow_mul]
  have halg (A B C D F G xm xp x2 : ℂ)
      (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
      (hF : F ≠ 0) (hxm : xm ≠ 0) (hx2 : x2 ≠ 0) :
      (xm * xp * A) *
          ((2 * B * C * D) / ((A * xm) * (B * x2) * D * F)) * G =
        2 * (C * G * xp / (x2 * F)) := by
    field_simp [hA, hB, hD, hF, hxm, hx2]
  convert halg (Upstream.finiteQPoch Q Q k)
      (Upstream.finiteQPoch (-Q ^ 2) (Q ^ 2) k)
      (((-1 : ℂ) ^ m *
          Upstream.finiteQPoch (Q⁻¹ ^ N) Q m) * Q ^ Nat.choose m 2)
      (Upstream.finiteQPoch r Q m)
      (Upstream.finiteQPoch (Q ^ (N + 1)) Q m)
      (r ^ ((2 * N + 3) * m))
      (1 - Q ^ m) (1 + Q ^ m) (1 + Q ^ (2 * m))
      hQprev hpairPrev hrPoch htail hminus hplusTwo using 1 <;>
    simp only [Q, m, pow_mul] <;> ring

theorem endpointEightPositiveTerm_eq_finiteBilateralPairTerm
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1)
    (N k : ℕ) (hk0 : 0 < k) (hkN : k ≤ N) :
    endpointEightPositiveTerm r N k =
      2 * finiteBilateralPairTerm r N k := by
  let Q : ℂ := r ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hr0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one r hr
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
  have hplusTwo : 1 + Q ^ (2 * k) ≠ 0 := by
    intro hzero
    have hpow : Q ^ (2 * k) = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm hpow
    rw [norm_pow, norm_neg, norm_one] at hnorm
    have hlt := pow_lt_one₀ (norm_nonneg Q) hQ
      (Nat.ne_of_gt (Nat.mul_pos (show 0 < (2 : ℕ) by norm_num) hk0))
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
      r ^ ((2 * N + 3) * k) = Q ^ (N * k) * r ^ (3 * k) := by
    calc
      r ^ ((2 * N + 3) * k) = r ^ (2 * (N * k) + 3 * k) := by
        congr 1
        ring
      _ = r ^ (2 * (N * k)) * r ^ (3 * k) := by rw [pow_add]
      _ = Q ^ (N * k) * r ^ (3 * k) := by
        rw [show r ^ (2 * (N * k)) = (r ^ 2) ^ (N * k) by
          rw [← pow_mul]]
  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  have hexponent :
      Q ^ Nat.choose k 2 * Q ^ Nat.choose k 2 *
          r ^ ((2 * N + 3) * k) / Q ^ (N * k) =
        r ^ (2 * k ^ 2 + k) := by
    rw [hsplit]
    calc
      Q ^ Nat.choose k 2 * Q ^ Nat.choose k 2 *
          (Q ^ (N * k) * r ^ (3 * k)) / Q ^ (N * k) =
          Q ^ Nat.choose k 2 * Q ^ Nat.choose k 2 * r ^ (3 * k) := by
        field_simp [hQNk]
      _ = r ^ (2 * k ^ 2 + k) := by
        dsimp [Q]
        rw [show (r ^ 2) ^ Nat.choose k 2 =
            r ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  unfold endpointEightPositiveTerm finiteBilateralPairTerm
  rw [hsolve, htailEq]
  dsimp only [Q] at hPN hPNmk hPNpk hQNk htail hplus hplusTwo hexponent ⊢
  field_simp [hPN, hPNmk, hPNpk, hQNk, htail, hplus, hplusTwo]
  have hclear := (div_eq_iff hQNk).mp hexponent
  simpa [pow_two, hsign, mul_assoc, mul_left_comm, mul_comm] using hclear

theorem extendedEightSum_endpoint_eq
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    extendedEightSum r 1 0 N =
      1 + 2 *
        (∑ k ∈ Finset.range N, finiteBilateralPairTerm r N (k + 1)) := by
  unfold extendedEightSum
  rw [Finset.sum_range_succ']
  simp only [extendedEightTerm_endpoint_zero]
  rw [add_comm _ 1, add_right_inj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k + 1 ≤ N :=
    Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hk)
  rw [extendedEightTerm_endpoint_succ_eq r hr,
    endpointEightPositiveTerm_eq_finiteBilateralPairTerm
      r hr0 hr N (k + 1) (by omega) hkN]

theorem specializedFourSum_endpoint_eq
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    specializedFourSum r 1 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteUnilateralTerm r N k := by
  unfold specializedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [specializedFourTerm_endpoint_eq r hr0 hr,
    endpointFourTerm_eq_finiteUnilateralTerm r hr0 hr N k hkN]

theorem finiteWatsonEndpoint
    (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (N : ℕ) :
    1 + 2 *
        (∑ k ∈ Finset.range N, finiteBilateralPairTerm r N (k + 1)) =
      (Upstream.finiteQPoch (r ^ 2) (r ^ 2) N /
        Upstream.finiteQPoch r (r ^ 2) N) *
        (∑ k ∈ Finset.range (N + 1), finiteUnilateralTerm r N k) := by
  rw [← extendedEightSum_endpoint_eq r hr0 hr,
    ← specializedFourSum_endpoint_eq r hr0 hr,
    ← Watson.specializedPrefactor_endpoint_eq r hr0]
  exact extendedFiniteIdentity_endpoint r hr0 hr N

end RNotes.PartII.Chapter03.Entry_3_6_6.WatsonI


