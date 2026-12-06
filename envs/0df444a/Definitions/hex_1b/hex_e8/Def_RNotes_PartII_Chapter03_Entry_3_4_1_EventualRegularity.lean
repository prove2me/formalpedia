-- Prove2me | Definitions.hex_1b.hex_e8.Def_RNotes_PartII_Chapter03_Entry_3_4_1_EventualRegularity
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_EventualRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:50:42.180341+00:00
-- url     : https://prove2.me/theorems/1be8b617-9059-56fd-a0d9-7b57e5e274e1
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_EventualRegularity
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_EventualRegularity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_EventualRegularity of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_ec.Def_RNotes_PartII_Chapter03_Entry_3_4_1_HomogeneousEndpoint

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: eventual regularity of the Watson deformation

The fixed-radius endpoint theorem applies continuity only after every finite
quotient has been certified non-singular along a punctured sequence.  This
module supplies that certificate for the Watson side along the canonical
Cauchy path `t_M = (q²)^(M+1)`.  Its elementary mechanism is two-sided: a
centered finite product splits into forward factors controlled by `(x;q²)_∞`
and reflected factors controlled by `(q²/x;q²)_∞`.
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open RNotes.Foundation.FiniteWatson
open Chapter02.LimitingSearsThomae

private theorem continuous_finiteQPoch_parameter' (Q : ℂ) (n : ℕ) :
    Continuous (fun t : ℂ => Upstream.finiteQPoch t Q n) := by
  induction n with
  | zero => simpa using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ n ih =>
      simp only [Upstream.finiteQPoch_succ]
      fun_prop

private theorem continuous_inverseParameterDeformation_parameter' (Q : ℂ) (n : ℕ) :
    Continuous (fun t : ℂ => inverseParameterDeformation Q t n) := by
  unfold inverseParameterDeformation
  fun_prop

private theorem inverseParameterDeformation_zero_ne_zero'
    (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    inverseParameterDeformation Q 0 n ≠ 0 := by
  rw [inverseParameterDeformation_at_zero]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero _ hQ)

private theorem eventually_finiteQPoch_linear_ne_zero
    {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0))
    (c Q : ℂ) (n : ℕ) :
    ∀ᶠ M in atTop, Upstream.finiteQPoch (c * u M) Q n ≠ 0 := by
  have ht : Tendsto (fun M => Upstream.finiteQPoch (c * u M) Q n)
      atTop (𝓝 (Upstream.finiteQPoch (c * 0) Q n)) :=
    (continuous_finiteQPoch_parameter' Q n).continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hu)
  have hne : Upstream.finiteQPoch (c * 0) Q n ≠ 0 := by
    simp [Upstream.finiteQPoch]
  exact ht.eventually_ne hne

private theorem eventually_inverseDeformation_linear_ne_zero
    {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0))
    (Q : ℂ) (hQ : Q ≠ 0) (c : ℂ) (n : ℕ) :
    ∀ᶠ M in atTop, inverseParameterDeformation Q (c * u M) n ≠ 0 := by
  have ht : Tendsto (fun M => inverseParameterDeformation Q (c * u M) n)
      atTop (𝓝 (inverseParameterDeformation Q (c * 0) n)) :=
    (continuous_inverseParameterDeformation_parameter' Q n).continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hu)
  have hne : inverseParameterDeformation Q (c * 0) n ≠ 0 := by
    simpa using inverseParameterDeformation_zero_ne_zero' Q hQ n
  exact ht.eventually_ne hne

private theorem eventually_finiteQPoch_reciprocal_linear_ne_zero
    {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0))
    (hu0 : ∀ M, u M ≠ 0) (Q : ℂ) (hQ : Q ≠ 0)
    (c : ℂ) (hc : c ≠ 0) (n : ℕ) :
    ∀ᶠ M in atTop, Upstream.finiteQPoch (1 / (c * u M)) Q n ≠ 0 := by
  filter_upwards [eventually_inverseDeformation_linear_ne_zero hu Q hQ c n] with M hdef
  have hs : c * u M ≠ 0 := mul_ne_zero hc (hu0 M)
  have hid := finitePoch_inv_mul_pow_eq_deformation Q (c * u M) hs n
  intro hz
  apply hdef
  rw [← hid, hz, zero_mul]

/-- Pointwise eventual statements over a bounded natural interval may be
intersected into one uniform eventual statement.  This is the finite-filter
step that lets a single tail of the Cauchy sequence handle every coefficient
in a fixed radius. -/
private theorem eventually_forall_le
    {P : ℕ → ℕ → Prop} (K : ℕ)
    (h : ∀ k, k ≤ K → ∀ᶠ M in atTop, P M k) :
    ∀ᶠ M in atTop, ∀ k, k ≤ K → P M k := by
  induction K with
  | zero =>
      filter_upwards [h 0 (by omega)] with M hM
      intro k hk
      have hk0 : k = 0 := by omega
      simpa [hk0] using hM
  | succ K ih =>
      have hprev : ∀ᶠ M in atTop, ∀ k, k ≤ K → P M k :=
        ih fun k hk => h k (by omega)
      filter_upwards [hprev, h (K + 1) (by omega)] with M hM hlast
      intro k hk
      by_cases hle : k ≤ K
      · exact hM k hle
      · have : k = K + 1 := by omega
        simpa [this] using hlast

/-- A nonzero infinite product controls every finite block beginning after a
fixed shift.  Splitting the prefix of length `R+K` at `R` isolates exactly
the required block. -/
private theorem finiteQPoch_shift_ne_zero_of_infinity_ne_zero
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) (R K : ℕ) :
    Upstream.finiteQPoch (x * Q ^ R) Q K ≠ 0 := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    x Q hQ (R + K)
  have hall : Upstream.finiteQPoch x Q (R + K) ≠ 0 := by
    intro hzero
    apply hinfinity
    rw [hsplit, hzero, zero_mul]
  rw [finiteQPoch_add x Q R K] at hall
  exact (mul_ne_zero_iff.mp hall).2

/-- Two-sided product admissibility also controls the inverse-deformation
polynomial at a centered power `Q^R/x`.  The reciprocal finite Pochhammer is
the centered block `x Q^{-R}`, and the remaining power of the deformation
parameter is nonzero. -/
private theorem inverseParameterDeformation_centered_ne_zero
    (x Q : ℂ) (hx : x ≠ 0) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hforward : qPochhammerInfinity x Q ≠ 0)
    (hbackward : qPochhammerInfinity (Q / x) Q ≠ 0)
    (R K : ℕ) :
    inverseParameterDeformation Q (Q ^ R / x) K ≠ 0 := by
  have hs : Q ^ R / x ≠ 0 := div_ne_zero (pow_ne_zero R hQ0) hx
  have hp : Upstream.finiteQPoch (1 / (Q ^ R / x)) Q K ≠ 0 := by
    have hcenter := finiteQPoch_centered_ne_zero x Q hQ0 hQ
      hforward hbackward R K
    convert hcenter using 2 <;> (try rfl)
    field_simp [hx, hQ0]
    rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero R hQ0)]
  rw [← finitePoch_inv_mul_pow_eq_deformation Q (Q ^ R / x) hs K]
  exact mul_ne_zero hp (pow_ne_zero K hs)

/-! ## Infinite-product package for centered Watson parameters

The twelve products below are exactly the forward/backward factor families
encountered when the terminating Watson parameters are shifted by the center
radius `N`.  Naming this package makes clear that eventual nonvanishing is
derived from global product admissibility rather than assumed separately for
each finite quotient.
-/

/-- Two-sided nonvanishing data for the six parameter families in the
centered terminating Watson transformation.  Each forward product controls
factors at nonnegative exponents; its backward partner controls the negative
exponents after reflecting `1 - xQ^{-r}` into the family `Q/x`. -/
structure WatsonCauchyProductRegular (a q : ℂ) : Prop where
  A_forward : qPochhammerInfinity (a ^ 2) (q ^ 2) ≠ 0
  A_backward : qPochhammerInfinity ((q ^ 2) / (a ^ 2)) (q ^ 2) ≠ 0
  AQ_forward : qPochhammerInfinity (a ^ 2 * (q ^ 2)) (q ^ 2) ≠ 0
  AQ_backward : qPochhammerInfinity (1 / (a ^ 2)) (q ^ 2) ≠ 0
  a_forward : qPochhammerInfinity a (q ^ 2) ≠ 0
  a_backward : qPochhammerInfinity ((q ^ 2) / a) (q ^ 2) ≠ 0
  aQ_forward : qPochhammerInfinity (a * (q ^ 2)) (q ^ 2) ≠ 0
  aQ_backward : qPochhammerInfinity (1 / a) (q ^ 2) ≠ 0
  aq_forward : qPochhammerInfinity (a * q) (q ^ 2) ≠ 0
  aq_backward : qPochhammerInfinity (q / a) (q ^ 2) ≠ 0
  negAq_forward : qPochhammerInfinity (-a * q) (q ^ 2) ≠ 0
  negAq_backward : qPochhammerInfinity (-q / a) (q ^ 2) ≠ 0
  q_forward : qPochhammerInfinity q (q ^ 2) ≠ 0

private theorem qPochhammerInfinity_predecessor_ne_zero
    (x Q : ℂ) (hQ : ‖Q‖ < 1) (hfactor : 1 - x ≠ 0)
    (hshift : qPochhammerInfinity (x * Q) Q ≠ 0) :
    qPochhammerInfinity x Q ≠ 0 := by
  rw [qPochhammerInfinity_eq_finite_mul_shift x Q hQ 1]
  simpa [Upstream.finiteQPoch] using mul_ne_zero hfactor hshift

/-- The global admissibility assumptions already present in Entry 3.4.1 imply
all twelve two-sided Watson product conditions, provided `a ≠ 1`.  The proof
splits `(aq;q)_∞` into its even and odd `q²` factors and then moves one step
backward with `(x;Q)_∞ = (1-x)(xQ;Q)_∞`.  Thus the extra package records
no new analytic hypothesis; it only exposes the factors needed by the
finite-radius argument. -/
theorem watsonCauchyProductRegular_of_admissible
    {a q : ℂ} (hsource : sourceDomain a q) (ha1 : a ≠ 1)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    WatsonCauchyProductRegular a q := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  rcases hbailey with
    ⟨hqa, hQa, hnegaq, hAQ, hQA, hqprod, h1pa, _hnega, hnegQa⟩
  have hsplit := qPochhammerInfinity_even_odd (a * q) q hsource.1
  have hsplit_ne :
      qPochhammerInfinity (a * q) (q ^ 2) *
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) ≠ 0 := by
    have hsplit_ne' :
        qPochhammerInfinity (a * q) (q ^ 2) *
          qPochhammerInfinity (a * q * q) (q ^ 2) ≠ 0 := by
      rw [← hsplit]
      exact hden.2.2.1
    simpa [pow_two, mul_assoc] using hsplit_ne'
  have haq_forward := (mul_ne_zero_iff.mp hsplit_ne).1
  have haQ_forward := (mul_ne_zero_iff.mp hsplit_ne).2
  have h1ma : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h1mA : 1 - a ^ 2 ≠ 0 := by
    intro hzero
    have hfactor : (1 - a) * (1 + a) = 0 := by
      calc
        (1 - a) * (1 + a) = 1 - a ^ 2 := by ring
        _ = 0 := hzero
    exact (mul_ne_zero h1ma h1pa) hfactor
  have h1mInvA : 1 - 1 / (a ^ 2) ≠ 0 := by
    intro hzero
    apply h1mA
    calc
      1 - a ^ 2 = -(a ^ 2) * (1 - 1 / (a ^ 2)) := by
        field_simp [hsource.2]
        <;> ring
      _ = 0 := by rw [hzero, mul_zero]
  have h1mInva : 1 - 1 / a ≠ 0 := by
    intro hzero
    apply h1ma
    calc
      1 - a = -a * (1 - 1 / a) := by
        field_simp [hsource.2]
        <;> ring
      _ = 0 := by rw [hzero, mul_zero]
  have ha_forward := qPochhammerInfinity_predecessor_ne_zero
    a (q ^ 2) hQ h1ma (by simpa [mul_comm] using haQ_forward)
  have hA_forward := qPochhammerInfinity_predecessor_ne_zero
    (a ^ 2) (q ^ 2) hQ h1mA hAQ
  have hAQ_backward := qPochhammerInfinity_predecessor_ne_zero
    (1 / (a ^ 2)) (q ^ 2) hQ h1mInvA (by
      convert hQA using 2 <;> (try rfl) <;> field_simp [hsource.2])
  have haQ_backward := qPochhammerInfinity_predecessor_ne_zero
    (1 / a) (q ^ 2) hQ h1mInva (by
      convert hQa using 2 <;> (try rfl) <;> field_simp [hsource.2])
  exact
    { A_forward := hA_forward
      A_backward := hQA
      AQ_forward := hAQ
      AQ_backward := hAQ_backward
      a_forward := ha_forward
      a_backward := hQa
      aQ_forward := by simpa [mul_comm] using haQ_forward
      aQ_backward := haQ_backward
      aq_forward := haq_forward
      aq_backward := hqa
      negAq_forward := hnegaq
      negAq_backward := by simpa [neg_div] using hden.2.2.2.1
      q_forward := hqprod }

/-- Along the canonical Cauchy path `t_M = (q²)^(M+1)`, every denominator in
the specialized terminating Watson transformation is eventually nonzero.
Static centered factors follow from the two-sided infinite products, while
the factors depending on `t_M` follow by continuity at `t=0`; reciprocal
parameters are first rewritten by the inverse-deformation polynomial.  This
is the Watson half of the regular-locus input to the homogeneous endpoint
theorem. -/
theorem eventually_specializedWatsonRegularAt
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedWatsonRegularAt a q N ((q ^ 2) ^ (M + 1)) := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hu : Tendsto u atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hQ0
  have hS : A * Q⁻¹ ^ (2 * N) ≠ 0 :=
    mul_ne_zero hA (pow_ne_zero _ (inv_ne_zero hQ0))
  have hb : a * q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hq) (pow_ne_zero _ (inv_ne_zero hQ0))
  have hc : a * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero ha (pow_ne_zero _ (inv_ne_zero hQ0))
  have he : -a * q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hq)
      (pow_ne_zero _ (inv_ne_zero hQ0))
  have h1S : 1 - A * Q⁻¹ ^ (2 * N) ≠ 0 := by
    have hcenter := finiteQPoch_centered_ne_zero A Q hQ0 hQ
      hprod.A_forward hprod.A_backward (2 * N) 1
    simpa [Upstream.finiteQPoch] using hcenter
  have hqN : Upstream.finiteQPoch Q Q (2 * N) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (2 * N)
  have haq2N1 :
      Upstream.finiteQPoch
        ((A * Q⁻¹ ^ (2 * N)) * Q) Q (2 * (2 * N) + 1) ≠ 0 := by
    have hbackward : qPochhammerInfinity (Q / (A * Q)) Q ≠ 0 := by
      convert hprod.AQ_backward using 1 <;> (try rfl) <;> dsimp [A, Q]
      field_simp [ha, hq]
    have hcenter := finiteQPoch_centered_ne_zero (A * Q) Q hQ0 hQ
      hprod.AQ_forward hbackward (2 * N) (4 * N + 1)
    convert hcenter using 1 <;> (try rfl) <;> ring
  have hbN : Upstream.finiteQPoch (a * q * Q⁻¹ ^ N) Q (2 * N) ≠ 0 := by
    have hbackward : qPochhammerInfinity (Q / (a * q)) Q ≠ 0 := by
      convert hprod.aq_backward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [ha, hq]
    exact finiteQPoch_centered_ne_zero (a * q) Q hQ0 hQ
      hprod.aq_forward hbackward N (2 * N)
  have hcN : Upstream.finiteQPoch (a * Q⁻¹ ^ N) Q (2 * N) ≠ 0 :=
    finiteQPoch_centered_ne_zero a Q hQ0 hQ
      hprod.a_forward hprod.a_backward N (2 * N)
  have heN : Upstream.finiteQPoch (-a * q * Q⁻¹ ^ N) Q (2 * N) ≠ 0 := by
    have hbackward : qPochhammerInfinity (Q / (-a * q)) Q ≠ 0 := by
      convert hprod.negAq_backward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [ha, hq]
    exact finiteQPoch_centered_ne_zero (-a * q) Q hQ0 hQ
      hprod.negAq_forward hbackward N (2 * N)
  have hlowerB : Upstream.finiteQPoch
      ((A * Q⁻¹ ^ (2 * N)) * Q / (a * q * Q⁻¹ ^ N)) Q (2 * N) ≠ 0 := by
    convert hbN using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring
  have hlowerC : Upstream.finiteQPoch
      ((A * Q⁻¹ ^ (2 * N)) * Q / (a * Q⁻¹ ^ N)) Q (2 * N) ≠ 0 := by
    have hbackward : qPochhammerInfinity (Q / (a * Q)) Q ≠ 0 := by
      convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [ha, hq]
    have hcenter := finiteQPoch_centered_ne_zero (a * Q) Q hQ0 hQ
      hprod.aQ_forward hbackward N (2 * N)
    convert hcenter using 2 <;> (try rfl) <;> field_simp [ha, hQ0] <;> ring
  have hlowerE : Upstream.finiteQPoch
      ((A * Q⁻¹ ^ (2 * N)) * Q / (-a * q * Q⁻¹ ^ N)) Q (2 * N) ≠ 0 := by
    convert heN using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring
  have hbalanceBC : Upstream.finiteQPoch
      ((A * Q⁻¹ ^ (2 * N)) * Q /
        ((a * q * Q⁻¹ ^ N) * (a * Q⁻¹ ^ N))) Q (2 * N + 1) ≠ 0 := by
    have hqprefix := finiteQPoch_ne_zero_of_norm_lt_one q Q hqn hQ (2 * N + 1)
    convert hqprefix using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0] <;> ring
  have hdEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero hu hu0 Q hQ0
    (Q ^ N) (pow_ne_zero N hQ0) (2 * N)
  have hlowerDEvent := eventually_finiteQPoch_linear_ne_zero hu
    (A * Q * Q⁻¹ ^ N) Q (2 * N)
  have hbalanceDEEvent := eventually_finiteQPoch_linear_ne_zero hu
    (-a * q) Q (2 * N + 1)
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero hu hu0 Q hQ0
    ((-a / q) * Q ^ (2 * N))
    (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr ha) hq) (pow_ne_zero _ hQ0))
    (2 * N)
  filter_upwards [hdEvent, hlowerDEvent, hbalanceDEEvent, htermEvent] with
    M hdM hlowerDM hbalanceDEM htermM
  unfold SpecializedWatsonRegularAt
  dsimp only
  refine
    { scalars := ⟨hS, hQ0, hb, hc, ?_, he, h1S⟩
      qN := hqN
      aq2N1 := haq2N1
      upperN := ⟨hbN, hcN, ?_, heN⟩
      lowerN := ⟨hlowerB, hlowerC, ?_, hlowerE⟩
      balanceN1 := ⟨hbalanceBC, ?_⟩
      terminatingFourN := ?_ }
  · exact mul_ne_zero
      (div_ne_zero one_ne_zero (hu0 M))
      (pow_ne_zero N (inv_ne_zero hQ0))
  · convert hdM using 2 <;> (try rfl)
    change 1 / u M * Q⁻¹ ^ N = 1 / (Q ^ N * u M)
    field_simp [hu0 M, hQ0]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ0)]
  · convert hlowerDM using 2 <;> (try rfl) <;> field_simp [hA, hQ0, hu0 M] <;> ring
  · convert hbalanceDEM using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0, hu0 M] <;> ring
  · convert htermM using 2 <;> (try rfl)
    have hcancel : (Q⁻¹ ^ N) ^ 2 * Q ^ (2 * N) = 1 := by
      rw [← pow_mul, show N * 2 = 2 * N by omega]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ0)]
    field_simp [ha, hq, hu0 M]
    have hcore :
        ((1 / q ^ 2) ^ N) ^ 2 * Q ^ (2 * N) * u M = u M := by
      rw [one_div]
      change (Q⁻¹ ^ N) ^ 2 * Q ^ (2 * N) * u M = u M
      rw [hcancel, one_mul]
    exact congrArg Neg.neg hcore

/-! ## Eventual regularity of the four Cauchy quotient blocks

Only seven finite-product families move with the Cauchy parameter.  We first
intersect their finitely many eventual nonvanishing statements.  All other
factors are static prefixes controlled by the endpoint package, by a forward
infinite product, or by the same two-sided centered-product lemma used for
Watson regularity.
-/

/-- Along `t_M=(q²)^(M+1)`, every denominator needed to reconstruct the four
centered Cauchy quotients and identify them with homogeneous deformations is
eventually nonzero.  The proof is factorwise and finite: moving ordinary
products tend to `(0;Q)_k=1`, moving reciprocal products are homogenized into
inverse-deformation polynomials, and static centered blocks are read from
two-sided infinite products. -/
theorem eventually_centeredCauchyDeformationRegular
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (N : ℕ)
    (hendpoint : FiniteHomogeneousEndpointRegular a q N)
    (hprod : WatsonCauchyProductRegular a q) :
    ∀ᶠ M in atTop,
      CenteredCauchyDeformationRegular a q ((q ^ 2) ^ (M + 1)) N := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hQ0

  have hfourMoving : ∀ᶠ M in atTop, ∀ k, k ≤ 2 * N →
      Upstream.finiteQPoch
        ((-q / (a * u M)) * Q⁻¹ ^ (2 * N)) Q k ≠ 0 := by
    apply eventually_forall_le (2 * N)
    intro k _hk
    have hevent := eventually_finiteQPoch_reciprocal_linear_ne_zero
      hu hu0 Q hQ0 ((-a / q) * Q ^ (2 * N))
      (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr ha) hq)
        (pow_ne_zero _ hQ0)) k
    filter_upwards [hevent] with M hM
    convert hM using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0, hu0 M] <;> ring
    rw [show N * 2 = 2 * N by omega, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero (2 * N) hQ0)]
  have heightMoving : ∀ᶠ M in atTop, ∀ k, k ≤ 2 * N →
      Upstream.finiteQPoch
        ((A * Q * u M) * Q⁻¹ ^ N) Q k ≠ 0 := by
    apply eventually_forall_le (2 * N)
    intro k _hk
    have hevent := eventually_finiteQPoch_linear_ne_zero hu
      (A * Q * Q⁻¹ ^ N) Q k
    filter_upwards [hevent] with M hM
    convert hM using 2 <;> (try rfl) <;> ring
  have hleftPositiveMoving : ∀ᶠ M in atTop, ∀ n, n ≤ N →
      Upstream.finiteQPoch (-q / (a * u M * Q ^ N)) Q n ≠ 0 := by
    apply eventually_forall_le N
    intro n _hn
    have hevent := eventually_finiteQPoch_reciprocal_linear_ne_zero
      hu hu0 Q hQ0 ((-a / q) * Q ^ N)
      (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr ha) hq)
        (pow_ne_zero _ hQ0)) n
    filter_upwards [hevent] with M hM
    convert hM using 2 <;> (try rfl) <;> field_simp [ha, hq, hQ0, hu0 M] <;> ring
  have hQtMoving : ∀ᶠ M in atTop, ∀ n, n ≤ N →
      Upstream.finiteQPoch (Q * u M) Q n ≠ 0 := by
    apply eventually_forall_le N
    intro n _hn
    exact eventually_finiteQPoch_linear_ne_zero hu Q Q n
  have hAQtMoving : ∀ᶠ M in atTop, ∀ n, n ≤ N →
      Upstream.finiteQPoch (A * Q * u M) Q n ≠ 0 := by
    apply eventually_forall_le N
    intro n _hn
    exact eventually_finiteQPoch_linear_ne_zero hu (A * Q) Q n
  have htargetMoving : ∀ᶠ M in atTop, ∀ n, n ≤ N →
      inverseParameterDeformation Q (-a * u M * Q ^ N / q) n ≠ 0 := by
    apply eventually_forall_le N
    intro n _hn
    have hevent := eventually_inverseDeformation_linear_ne_zero hu Q hQ0
      (-a * Q ^ N / q) n
    filter_upwards [hevent] with M hM
    convert hM using 2 <;> (try rfl) <;> field_simp [hq] <;> ring

  filter_upwards [hfourMoving, heightMoving, hleftPositiveMoving,
    hQtMoving, hAQtMoving, htargetMoving] with
    M hfourM heightM hleftPositiveM hQtM hAQtM htargetM
  have hqprefix : ∀ k, Upstream.finiteQPoch Q Q k ≠ 0 :=
    fun k => finiteEulerPochhammer_ne_zero Q hQ k
  have hQshift : ∀ k, Upstream.finiteQPoch (Q ^ (N + 1)) Q k ≠ 0 :=
    fun k => finiteQPoch_ne_zero_of_norm_lt_one (Q ^ (N + 1)) Q
      (by simpa [norm_pow] using
        pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero N)) hQ k
  have hAQshift : ∀ k,
      Upstream.finiteQPoch (A * Q ^ (N + 1)) Q k ≠ 0 := by
    intro k
    have h := finiteQPoch_shift_ne_zero_of_infinity_ne_zero
      (A * Q) Q hQ hprod.AQ_forward N k
    convert h using 2 <;> (try rfl) <;> ring
  have hQAshift : ∀ k,
      Upstream.finiteQPoch (Q ^ (N + 1) / A) Q k ≠ 0 := by
    intro k
    have h := finiteQPoch_shift_ne_zero_of_infinity_ne_zero
      (Q / A) Q hQ hprod.A_backward N k
    convert h using 2 <;> (try rfl) <;> field_simp [hA] <;> ring
  have hstaticInverse : ∀ m,
      inverseParameterDeformation Q (Q ^ N / q) m ≠ 0 := by
    intro m
    have hback : qPochhammerInfinity (Q / q) Q ≠ 0 := by
      convert hprod.q_forward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [hq]
    exact inverseParameterDeformation_centered_ne_zero
      q Q hq hQ0 hQ hprod.q_forward hback N m
  have hpositiveVwp : 1 - A ≠ 0 := by
    have hcenter := finiteQPoch_centered_ne_zero A Q hQ0 hQ
      hprod.A_forward hprod.A_backward 0 1
    simpa [Upstream.finiteQPoch] using hcenter
  have hcentralVwp : 1 - A * Q⁻¹ ^ (2 * N) ≠ 0 := by
    have hcenter := finiteQPoch_centered_ne_zero A Q hQ0 hQ
      hprod.A_forward hprod.A_backward (2 * N) 1
    simpa [Upstream.finiteQPoch] using hcenter

  refine
    { scalars := ⟨ha, hq, hu0 M⟩
      fourRawDen := ?_
      eightRawDen := ?_
      leftPositiveDen := ?_
      leftNegativeDen := ?_
      rightPositiveDen := ?_
      rightNegativeDen := ?_
      positiveVwp := by simpa [A] using hpositiveVwp
      negativeVwp := ?_
      leftPositiveTargetDen := ?_ }
  · intro k hk
    unfold entryCauchyFourRawDen
    dsimp only
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hqprefix k)
      (finiteQPoch_centered_ne_zero (a * q) Q hQ0 hQ
        hprod.aq_forward (by
          convert hprod.aq_backward using 1 <;> (try rfl) <;> dsimp [Q] <;>
            field_simp [ha, hq]) N k))
      (finiteQPoch_centered_ne_zero (a * Q) Q hQ0 hQ
        hprod.aQ_forward (by
          convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q] <;>
            field_simp [ha, hq]) N k))
      (hfourM k hk)
  · intro k hk
    unfold entryCauchyEightRawDen
    dsimp only
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by simpa [A, Q] using hcentralVwp) (hqprefix k))
      (finiteQPoch_centered_ne_zero (a * q) Q hQ0 hQ
        hprod.aq_forward (by
          convert hprod.aq_backward using 1 <;> (try rfl) <;> dsimp [Q] <;>
            field_simp [ha, hq]) N k))
      (finiteQPoch_centered_ne_zero (a * Q) Q hQ0 hQ
        hprod.aQ_forward (by
          convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q] <;>
            field_simp [ha, hq]) N k))
      (heightM k hk))
      (finiteQPoch_centered_ne_zero (-a * q) Q hQ0 hQ
        hprod.negAq_forward (by
          convert hprod.negAq_backward using 1 <;> (try rfl) <;> dsimp [Q] <;>
            field_simp [ha, hq]) N k))
      (by simpa [A, Q] using
        (finiteQPoch_shift_ne_zero_of_infinity_ne_zero
          (A * Q) Q hQ hprod.AQ_forward 0 k))
  · intro n hn
    unfold cauchyLeftPositiveDen
    dsimp only
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by simpa [Q] using (finiteQPoch_shift_ne_zero_of_infinity_ne_zero
        (a * q) Q hQ hprod.aq_forward 0 n))
      (by simpa [Q] using (finiteQPoch_shift_ne_zero_of_infinity_ne_zero
        (a * Q) Q hQ hprod.aQ_forward 0 n)))
      (by simpa [Q] using hQshift n)) (hleftPositiveM n hn)
  · intro m hm hmN
    unfold cauchyLeftNegativeDen
    dsimp only
    exact mul_ne_zero (mul_ne_zero (hQtM m hmN)
      (hendpoint.leftNegativeCoreDen m hm hmN))
      (mul_ne_zero (hQshift m) (hstaticInverse m))
  · intro n hn
    unfold cauchyRightPositiveDen
    dsimp only
    exact mul_ne_zero (mul_ne_zero
      (hendpoint.rightPositiveCoreDen n hn) (hAQtM n hn))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ0)
        (by simpa [Q] using hQshift n))
        (by simpa [A, Q] using hAQshift n))
  · intro m hm hmN
    unfold cauchyRightNegativeDen
    dsimp only
    exact mul_ne_zero (mul_ne_zero
      (hendpoint.rightNegativeCoreDen m hm hmN) (hQtM m hmN))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ0)
        (by simpa [Q] using hQshift m))
        (by simpa [A, Q] using hQAshift m))
  · intro m _hm _hmN
    have hcenter := finiteQPoch_centered_ne_zero A Q hQ0 hQ
      hprod.A_forward hprod.A_backward (2 * m) 1
    simpa [Upstream.finiteQPoch, A, Q] using hcenter
  · intro n hn
    exact mul_ne_zero (hendpoint.leftPositiveCoreDen n hn)
      (mul_ne_zero (hQshift n) (htargetM n hn))

/-! ## Fixed-radius homogeneous Watson identity

The two eventual regularity producers now meet the continuity theorem from
the endpoint module.  This removes the reciprocal Watson parameter at
`t=0` without ever evaluating it there: the conventional finite identity is
used only at regular nonzero members of the Cauchy path.
-/

/-- Under the source and Bailey product admissibility conditions, the
normalized terminating Watson identity has its genuine homogeneous endpoint
at every fixed radius `N`.  The additional generic exclusion `a≠1`, together
with the admitted `1+a≠0`, supplies the two initial factors needed when the
centered products are reflected.  The proof takes the limit along
`(q²)^(M+1)` after independently deriving both Watson and Cauchy regularity
on a common tail. -/
theorem finiteWatsonDeformationNormalized_zero_of_admissible
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0) (ha1 : a ≠ 1)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) (N : ℕ) :
    finiteBaileyPrefactorCore a q 0 N *
        finiteRightDeformationSum a q 0 N =
      finiteLeftDeformationSum a q 0 N := by
  let Q : ℂ := q ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hendpoint := finiteHomogeneousEndpointRegular_of_admissible
    hsource hq hden hbailey N
  have hproducts := watsonCauchyProductRegular_of_admissible
    hsource ha1 hden hbailey
  have hwatson := eventually_specializedWatsonRegularAt
    hsource.2 hq hsource.1 hproducts N
  have hcauchy := eventually_centeredCauchyDeformationRegular
    hsource.2 hq hsource.1 N hendpoint hproducts
  apply finiteWatsonDeformationNormalized_zero_of_eventually_regular
    a q N u hendpoint hu
  filter_upwards [hwatson, hcauchy] with M hW hC
  exact ⟨by simpa [u, Q] using hW, by simpa [u, Q] using hC⟩

end RNotes.PartII.Chapter03.Entry_3_4_1


