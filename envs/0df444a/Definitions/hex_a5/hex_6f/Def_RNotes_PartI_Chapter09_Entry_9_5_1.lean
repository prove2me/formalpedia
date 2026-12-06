-- Prove2me | Definitions.hex_a5.hex_6f.Def_RNotes_PartI_Chapter09_Entry_9_5_1
-- name    : RNotes_PartI_Chapter09_Entry_9_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:44:30.732817+00:00
-- url     : https://prove2.me/theorems/a56f0be6-c263-5ef4-b030-0dd889909c71
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_5_1
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_5_1 of the rnote repository at 70aab5fc.

import Definitions.hex_41.hex_bd.Def_RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.5.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 237,
notebook p. 37.

The source proof specializes Rogers--Fine (9.1.1) at

* base `Q = q^2`,
* `b = -a*q^3`,
* reciprocal parameter `c / τ` with `c = a^2*q^2`, and
* `t = τ`,

then lets `τ -> 0`.

The existing `RogersFineReciprocalEndpoint` package already performs this
regrouping through

    affinePochhammer τ c Q n = ∏ k<n (τ - c*Q^k),

so there is no termwise `1/τ` singularity.  Its published left-series
endpoint theorem assumes `‖c‖ < 1` only because it uses the coarse bound
`(‖τ‖ + ‖c‖)^n`.  That restriction is not intrinsic.  Below we replace it
with the factorwise majorant

    ∏ k<n (1/2 + ‖c‖ * ‖Q‖^k),

whose consecutive ratio tends to `1/2`; hence it is summable for every
`c`.  This closes the source limiting argument for arbitrary complex `a`.

After specialization both endpoint series have the common factor
`1 + a*q`.  The printed denominator at `n = 0` implies this factor is
nonzero, so it can be cancelled without any extra hypothesis on `a`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_5_1

open RNotes
open RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

/-- The chapter convention `|q| < 1`; the repository writes complex
absolute value with the norm notation. -/
def printedDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Every finite denominator appearing in the printed left series is
nonzero. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-a * q) (q ^ 2) (n + 1) ≠ 0

noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) /
    Upstream.finiteQPoch (-a * q) (q ^ 2) (n + 1)

noncomputable def literalLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q n

noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n) * q ^ (3 * n * n + 2 * n) *
    (1 - a * q ^ (2 * n + 1))

noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

noncomputable def literalStatement (a q : ℂ) : Prop :=
  literalLeftSeries a q = literalRightSeries a q

/-! ## Elementary domain and denominator lemmas -/

theorem norm_q_pow_lt_one
    (a q : ℂ) (hq : printedDomain a q) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  have hq' : ‖q‖ < 1 := by
    simpa [printedDomain] using hq
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq' hk

/-- Expose the initial factor in the printed denominator. -/
theorem finitePoch_succ_shift (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (-a * q) (q ^ 2) (n + 1) =
      (1 + a * q) *
        Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n := by
  calc
    Upstream.finiteQPoch (-a * q) (q ^ 2) (n + 1) =
        (1 - (-a * q)) *
          Upstream.finiteQPoch ((-a * q) * (q ^ 2)) (q ^ 2) n :=
      finiteQPoch_succ_head (-a * q) (q ^ 2) n
    _ = (1 + a * q) *
          Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n := by
      rw [show 1 - (-a * q) = 1 + a * q by ring,
        show (-a * q) * (q ^ 2) = -a * q ^ 3 by ring]

/-- The printed admissibility hypothesis also gives all shorter prefixes. -/
theorem denominatorPrefixesAdmissible
    (a q : ℂ) (hden : DenominatorAdmissible a q) :
    RogersFine.DenominatorAdmissible (-a * q) (q ^ 2) := by
  intro n
  cases n with
  | zero => exact Upstream.finiteQPoch_zero (-a * q) (q ^ 2) ▸ one_ne_zero
  | succ n => simpa [Nat.succ_eq_add_one] using hden n

/-- The denominator at `n=0` contains the factor `1+a*q`. -/
theorem one_add_aq_ne_zero
    (a q : ℂ) (hden : DenominatorAdmissible a q) :
    1 + a * q ≠ 0 := by
  have h0 := hden 0
  rw [finitePoch_succ_shift a q 0] at h0
  exact left_ne_zero_of_mul h0

/-- Removing the nonzero first factor leaves the Rogers--Fine denominator
`(-a*q^3;q^2)_n`. -/
theorem shiftedDenominatorAdmissible
    (a q : ℂ) (hden : DenominatorAdmissible a q) :
    RogersFine.DenominatorAdmissible (-a * q ^ 3) (q ^ 2) := by
  intro n
  have hn := hden n
  rw [finitePoch_succ_shift a q n] at hn
  exact right_ne_zero_of_mul hn

/-- A small algebra helper used in both the finite-product shift and the
right endpoint factorization. -/
theorem aq_squaredBase_pow (a q : ℂ) (n : ℕ) :
    a * q * (q ^ 2) ^ n = a * q ^ (2 * n + 1) := by
  rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [pow_mul]]
  rw [pow_succ']
  ring

/-- The finite q-Pochhammer parameter-shift relation in the exact form
needed by the specialization. -/
theorem finitePoch_shift_cancellation (a q : ℂ) (n : ℕ) :
    (1 + a * q) *
        Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n =
      (1 + a * q ^ (2 * n + 1)) *
        Upstream.finiteQPoch (-a * q) (q ^ 2) n := by
  have hfirst : (1 : ℂ) - (-a * q) = 1 + a * q := by
    ring
  have hparam : (-a * q) * (q ^ 2) = -a * q ^ 3 := by
    ring
  have hlastFactor :
      (1 : ℂ) - (-a * q) * (q ^ 2) ^ n =
        1 + a * q ^ (2 * n + 1) := by
    rw [show (-a * q) * (q ^ 2) ^ n =
      -(a * q * (q ^ 2) ^ n) by ring,
      aq_squaredBase_pow]
    ring
  have h := finiteQPoch_parameter_shift (-a * q) (q ^ 2) n
  rw [hfirst, hparam, hlastFactor] at h
  exact h

/-! ## Absolute convergence of the two printed series -/

/-- The left numerator is a standard one-sided theta summand. -/
theorem literalLeftNumerator_eq_thetaNatTerm
    (a q : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) =
      thetaNatTerm (-(a ^ 2) * q ^ 2) (q ^ 2) n := by
  have heven : 2 ∣ n * (n - 1) := by
    exact even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' heven
  have hexp :
      2 * n + 2 * Nat.choose n 2 = n * (n + 1) := by
    rw [hchoose]
    cases n with
    | zero => simp
    | succ n =>
        simp only [Nat.succ_sub_one]
        ring
  have hparam :
      (-(a ^ 2) * q ^ 2) ^ n =
        (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (2 * n) := by
    rw [mul_pow, neg_pow,
      show (a ^ 2) ^ n = a ^ (2 * n) by rw [pow_mul],
      show (q ^ 2) ^ n = q ^ (2 * n) by rw [pow_mul]]
  have hbase :
      (q ^ 2) ^ Nat.choose n 2 = q ^ (2 * Nat.choose n 2) := by
    rw [pow_mul]
  calc
    (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) =
        (-1 : ℂ) ^ n * a ^ (2 * n) *
          q ^ (2 * n + 2 * Nat.choose n 2) := by
      rw [hexp]
    _ = thetaNatTerm (-(a ^ 2) * q ^ 2) (q ^ 2) n := by
      unfold thetaNatTerm
      rw [hparam, hbase, pow_add]
      ring

/-- The monomial on the printed right is another theta summand. -/
theorem literalRightCore_eq_thetaNatTerm
    (a q : ℂ) (n : ℕ) :
    a ^ (3 * n) * q ^ (3 * n * n + 2 * n) =
      thetaNatTerm (a ^ 3 * q ^ 5) (q ^ 6) n := by
  have heven : 2 ∣ n * (n - 1) := by
    exact even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' heven
  have hexp :
      5 * n + 6 * Nat.choose n 2 = 3 * n * n + 2 * n := by
    calc
      5 * n + 6 * Nat.choose n 2 =
          5 * n + 3 * (2 * Nat.choose n 2) := by ring
      _ = 5 * n + 3 * (n * (n - 1)) := by rw [hchoose]
      _ = 3 * n * n + 2 * n := by
        cases n with
        | zero => simp
        | succ n =>
            simp only [Nat.succ_sub_one]
            ring
  have hparam :
      (a ^ 3 * q ^ 5) ^ n =
        a ^ (3 * n) * q ^ (5 * n) := by
    rw [mul_pow,
      show (a ^ 3) ^ n = a ^ (3 * n) by rw [pow_mul],
      show (q ^ 5) ^ n = q ^ (5 * n) by rw [pow_mul]]
  have hbase :
      (q ^ 6) ^ Nat.choose n 2 = q ^ (6 * Nat.choose n 2) := by
    rw [pow_mul]
  calc
    a ^ (3 * n) * q ^ (3 * n * n + 2 * n) =
        a ^ (3 * n) * q ^ (5 * n + 6 * Nat.choose n 2) := by
      rw [hexp]
    _ = thetaNatTerm (a ^ 3 * q ^ 5) (q ^ 6) n := by
      unfold thetaNatTerm
      rw [hparam, hbase, pow_add]
      ring

/-- Absolute convergence of the printed left series on the full chapter
disk, assuming only the explicit denominator condition. -/
theorem literalLeftTerm_summable
    (a q : ℂ) (hq : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    Summable (literalLeftTerm a q) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    norm_q_pow_lt_one a q hq 2 (by norm_num)
  have hprefix :
      RogersFine.DenominatorAdmissible (-a * q) (q ^ 2) :=
    denominatorPrefixesAdmissible a q hden
  have hinf : qPochhammerInfinity (-a * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-a * q) (q ^ 2) hq2 hprefix
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-a * q) (q ^ 2) hq2 hinf
  have htheta :=
    summable_thetaNatTerm (-(a ^ 2) * q ^ 2) (q ^ 2) hq2
  have hmajor : Summable (fun n : ℕ =>
      C * ‖thetaNatTerm (-(a ^ 2) * q ^ 2) (q ^ 2) n‖) :=
    htheta.norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [literalLeftTerm, div_eq_mul_inv,
    literalLeftNumerator_eq_thetaNatTerm a q n, norm_mul]
  calc
    ‖thetaNatTerm (-(a ^ 2) * q ^ 2) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-a * q) (q ^ 2) (n + 1))⁻¹‖ ≤
        ‖thetaNatTerm (-(a ^ 2) * q ^ 2) (q ^ 2) n‖ * C :=
      mul_le_mul_of_nonneg_left (hC (n + 1)) (norm_nonneg _)
    _ = C * ‖thetaNatTerm (-(a ^ 2) * q ^ 2) (q ^ 2) n‖ := by
      ring

/-- Absolute convergence of the printed right series for every `a`. -/
theorem literalRightTerm_summable
    (a q : ℂ) (hq : printedDomain a q) :
    Summable (literalRightTerm a q) := by
  have hq' : ‖q‖ < 1 := by
    simpa [printedDomain] using hq
  have hq6 : ‖q ^ 6‖ < 1 :=
    norm_q_pow_lt_one a q hq 6 (by norm_num)
  have htheta :=
    summable_thetaNatTerm (a ^ 3 * q ^ 5) (q ^ 6) hq6
  have hmajor : Summable (fun n : ℕ =>
      (1 + ‖a‖) *
        ‖thetaNatTerm (a ^ 3 * q ^ 5) (q ^ 6) n‖) :=
    htheta.norm.mul_left (1 + ‖a‖)
  apply hmajor.of_norm_bounded
  intro n
  have hqpow : ‖q ^ (2 * n + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq'.le
  have hfactor :
      ‖1 - a * q ^ (2 * n + 1)‖ ≤ 1 + ‖a‖ := by
    calc
      ‖1 - a * q ^ (2 * n + 1)‖ ≤
          ‖(1 : ℂ)‖ + ‖a * q ^ (2 * n + 1)‖ :=
        norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖q ^ (2 * n + 1)‖ := by
        rw [norm_one, norm_mul]
      _ ≤ 1 + ‖a‖ * 1 := by
        gcongr
      _ = 1 + ‖a‖ := by ring
  rw [literalRightTerm, literalRightCore_eq_thetaNatTerm a q n,
    norm_mul]
  calc
    ‖thetaNatTerm (a ^ 3 * q ^ 5) (q ^ 6) n‖ *
          ‖1 - a * q ^ (2 * n + 1)‖ ≤
        ‖thetaNatTerm (a ^ 3 * q ^ 5) (q ^ 6) n‖ *
          (1 + ‖a‖) :=
      mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
    _ = (1 + ‖a‖) *
        ‖thetaNatTerm (a ^ 3 * q ^ 5) (q ^ 6) n‖ := by
      ring

/-! ## The unrestricted reciprocal-parameter endpoint

The key point is that after the exact finite-product regrouping

    τ^n (c/τ;Q)_n = ∏ k<n (τ - c*Q^k),

we do **not** bound the whole product by `(‖τ‖+‖c‖)^n`.  On a tail where
`‖τ‖ ≤ 1/2`, each factor is bounded by `1/2 + ‖c‖‖Q‖^k`.  The resulting
majorant has ratio tending to `1/2`, so it is summable for arbitrary `c`.
-/

noncomputable def affineEndpointMajorant
    (c Q : ℂ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + ‖c‖ * ‖Q‖ ^ k)

theorem affineEndpointMajorant_nonneg
    (c Q : ℂ) (n : ℕ) :
    0 ≤ affineEndpointMajorant c Q n := by
  unfold affineEndpointMajorant
  exact Finset.prod_nonneg (fun _ _ => by positivity)

@[simp] theorem affineEndpointMajorant_succ
    (c Q : ℂ) (n : ℕ) :
    affineEndpointMajorant c Q (n + 1) =
      affineEndpointMajorant c Q n *
        ((1 / 2 : ℝ) + ‖c‖ * ‖Q‖ ^ n) := by
  simp [affineEndpointMajorant, Finset.prod_range_succ]

/-- The factorwise endpoint majorant is summable for arbitrary `c`. -/
theorem affineEndpointMajorant_summable
    (c Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (affineEndpointMajorant c Q) := by
  refine summable_of_ratio_norm_eventually_le
    (by norm_num : (3 / 4 : ℝ) < 1) ?_
  have hqpow : Tendsto (fun n : ℕ => ‖Q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ
  have hscale :
      Tendsto (fun n : ℕ => ‖c‖ * ‖Q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hqpow :
      Tendsto (fun n : ℕ => ‖c‖ * ‖Q‖ ^ n)
        atTop (𝓝 (‖c‖ * 0)))
  have hev :
      ∀ᶠ n : ℕ in atTop,
        ‖c‖ * ‖Q‖ ^ n ≤ (1 / 4 : ℝ) :=
    hscale.eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hev] with n hn
  have hM0 : 0 ≤ affineEndpointMajorant c Q n :=
    affineEndpointMajorant_nonneg c Q n
  have hf0 :
      0 ≤ (1 / 2 : ℝ) + ‖c‖ * ‖Q‖ ^ n := by
    positivity
  have hf :
      (1 / 2 : ℝ) + ‖c‖ * ‖Q‖ ^ n ≤ 3 / 4 := by
    linarith
  calc
    ‖affineEndpointMajorant c Q (n + 1)‖ =
        affineEndpointMajorant c Q n *
          ((1 / 2 : ℝ) + ‖c‖ * ‖Q‖ ^ n) := by
      rw [affineEndpointMajorant_succ, norm_mul,
        Real.norm_of_nonneg hM0, Real.norm_of_nonneg hf0]
    _ ≤ affineEndpointMajorant c Q n * (3 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_left hf hM0
    _ = (3 / 4 : ℝ) * ‖affineEndpointMajorant c Q n‖ := by
      rw [Real.norm_of_nonneg hM0]
      ring

/-- Factorwise norm control for the polynomial endpoint product. -/
theorem norm_affinePochhammer_endpoint_le
    (c Q τ : ℂ) (hτ : ‖τ‖ ≤ (1 / 2 : ℝ)) (n : ℕ) :
    ‖Entry_1_6_1.affinePochhammer τ c Q n‖ ≤
      affineEndpointMajorant c Q n := by
  induction n with
  | zero =>
      simp [Entry_1_6_1.affinePochhammer, affineEndpointMajorant]
  | succ n ih =>
      have hfactor :
          ‖τ - c * Q ^ n‖ ≤
            (1 / 2 : ℝ) + ‖c‖ * ‖Q‖ ^ n := by
        calc
          ‖τ - c * Q ^ n‖ ≤ ‖τ‖ + ‖c * Q ^ n‖ :=
            norm_sub_le _ _
          _ = ‖τ‖ + ‖c‖ * ‖Q‖ ^ n := by
            rw [norm_mul, norm_pow]
          _ ≤ (1 / 2 : ℝ) + ‖c‖ * ‖Q‖ ^ n :=
            add_le_add_left hτ _
      rw [Entry_1_6_1.affinePochhammer_succ, norm_mul,
        affineEndpointMajorant_succ]
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (affineEndpointMajorant_nonneg c Q n)

/-- The left reciprocal-parameter endpoint is valid for every `c`, not just
`‖c‖ < 1`. -/
theorem tendsto_leftSeries_unrestricted
    (c b Q : ℂ) (hQ : ‖Q‖ < 1)
    (hb : RogersFine.DenominatorAdmissible b Q) :
    Tendsto
      (fun N : ℕ =>
        RogersFineReciprocalEndpoint.leftSeries
          c b Q (RogersFineReciprocalEndpoint.endpointPath Q N))
      atTop
      (𝓝 (RogersFineReciprocalEndpoint.leftSeries c b Q 0)) := by
  have hinf : qPochhammerInfinity b Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch b Q hQ hb
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound b Q hQ hinf
  have hsmall :
      ∀ᶠ N : ℕ in atTop,
        ‖RogersFineReciprocalEndpoint.endpointPath Q N‖ ≤
          (1 / 2 : ℝ) :=
    (tendsto_norm.comp
      (RogersFineReciprocalEndpoint.tendsto_endpointPath Q hQ)).eventually
      (eventually_le_nhds (by simpa using (show (0 : ℝ) < 1 / 2 by norm_num)))
  have hbound : Summable (fun n : ℕ =>
      C * affineEndpointMajorant c Q n) :=
    (affineEndpointMajorant_summable c Q hQ).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖RogersFineReciprocalEndpoint.leftTerm
            c b Q (RogersFineReciprocalEndpoint.endpointPath Q N) n‖ ≤
          C * affineEndpointMajorant c Q n := by
    filter_upwards [hsmall] with N hN n
    have haff := norm_affinePochhammer_endpoint_le
      c Q (RogersFineReciprocalEndpoint.endpointPath Q N) hN n
    rw [RogersFineReciprocalEndpoint.leftTerm, norm_mul]
    calc
      _ ≤ affineEndpointMajorant c Q n * C :=
        mul_le_mul haff (hC n) (norm_nonneg _)
          (affineEndpointMajorant_nonneg c Q n)
      _ = C * affineEndpointMajorant c Q n := by ring
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (RogersFineReciprocalEndpoint.tendsto_leftTerm c b Q hQ)
    hdominated
  simpa [RogersFineReciprocalEndpoint.leftSeries] using ht

/-- Rogers--Fine at the reciprocal endpoint, with no size restriction on
`c`.  The right endpoint theorem in the shared module is already
unrestricted; only the left Tannery estimate needed strengthening. -/
theorem endpointIdentity_unrestricted
    (c b Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hb : RogersFine.DenominatorAdmissible b Q) :
    RogersFineReciprocalEndpoint.leftSeries c b Q 0 =
      RogersFineReciprocalEndpoint.rightSeries c b Q 0 := by
  have heq (N : ℕ) :
      (1 - RogersFineReciprocalEndpoint.endpointPath Q N) *
          RogersFineReciprocalEndpoint.leftSeries
            c b Q (RogersFineReciprocalEndpoint.endpointPath Q N) =
        RogersFineReciprocalEndpoint.rightSeries
          c b Q (RogersFineReciprocalEndpoint.endpointPath Q N) :=
    RogersFineReciprocalEndpoint.deformedIdentity
      c b Q (RogersFineReciprocalEndpoint.endpointPath Q N)
      ⟨hQ,
        RogersFineReciprocalEndpoint.endpointPath_norm_lt_one Q hQ N⟩
      hb
      (RogersFineReciprocalEndpoint.endpointPath_ne_zero Q hQ0 N)
  have hleft : Tendsto
      (fun N : ℕ =>
        (1 - RogersFineReciprocalEndpoint.endpointPath Q N) *
          RogersFineReciprocalEndpoint.leftSeries
            c b Q (RogersFineReciprocalEndpoint.endpointPath Q N))
      atTop (𝓝 (RogersFineReciprocalEndpoint.leftSeries c b Q 0)) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hscalar : Tendsto
        (fun N : ℕ =>
          (1 : ℂ) - RogersFineReciprocalEndpoint.endpointPath Q N)
        atTop (𝓝 1) := by
      simpa using hone.sub
        (RogersFineReciprocalEndpoint.tendsto_endpointPath Q hQ)
    simpa using hscalar.mul
      (tendsto_leftSeries_unrestricted c b Q hQ hb)
  have hright :=
    RogersFineReciprocalEndpoint.tendsto_rightSeries c b Q hQ hb
  have hright' : Tendsto
      (fun N : ℕ =>
        (1 - RogersFineReciprocalEndpoint.endpointPath Q N) *
          RogersFineReciprocalEndpoint.leftSeries
            c b Q (RogersFineReciprocalEndpoint.endpointPath Q N))
      atTop (𝓝 (RogersFineReciprocalEndpoint.rightSeries c b Q 0)) :=
    hright.congr'
      (Eventually.of_forall fun N => (heq N).symm)
  exact tendsto_nhds_unique hleft hright'

/-! ## Exact endpoint specialization -/

/-- The first affine endpoint product is exactly the printed numerator. -/
theorem affineFirst_specialization (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer
        0 (a ^ 2 * q ^ 2) (q ^ 2) n =
      (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) := by
  rw [Entry_1_6_1.affinePochhammer_zero]
  rw [show (a ^ 2 * q ^ 2) ^ n =
      a ^ (2 * n) * q ^ (2 * n) by
    rw [mul_pow,
      show (a ^ 2) ^ n = a ^ (2 * n) by rw [pow_mul],
      show (q ^ 2) ^ n = q ^ (2 * n) by rw [pow_mul]]]
  rw [show (q ^ 2) ^ Entry_1_6_1.backwardTriangular n =
      q ^ (2 * Entry_1_6_1.backwardTriangular n) by
    rw [pow_mul]]
  have hback := Entry_1_6_1.backwardTriangular_add n
  have htri := RNotesQseries.two_mul_triangular n
  have hexp :
      2 * n + 2 * Entry_1_6_1.backwardTriangular n =
        n * (n + 1) := by
    omega
  calc
    (-1 : ℂ) ^ n *
          (a ^ (2 * n) * q ^ (2 * n)) *
          q ^ (2 * Entry_1_6_1.backwardTriangular n) =
        (-1 : ℂ) ^ n * a ^ (2 * n) *
          (q ^ (2 * n) *
            q ^ (2 * Entry_1_6_1.backwardTriangular n)) := by
      ring
    _ = (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) := by
      rw [← pow_add, hexp]

/-- The second affine product supplies the finite product that will cancel
against the shifted Rogers--Fine denominator. -/
theorem affineSecond_specialization (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer
        (-a * q ^ 3) ((a ^ 2 * q ^ 2) * (q ^ 2)) (q ^ 2) n =
      (-a * q ^ 3) ^ n *
        Upstream.finiteQPoch (-a * q) (q ^ 2) n := by
  induction n with
  | zero =>
      simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ, ih,
        Upstream.finiteQPoch_succ, pow_succ]
      ring

/-- The monomial part of the specialized right endpoint is the printed
cubic monomial. -/
theorem endpointMonomial_specialization
    (a q : ℂ) (n : ℕ) :
    ((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))) *
        (-a * q ^ 3) ^ n *
        (q ^ 2) ^ (n * (n - 1)) =
      a ^ (3 * n) * q ^ (3 * n * n + 2 * n) := by
  have hneg :
      (-a * q ^ 3) ^ n =
        (-1 : ℂ) ^ n * a ^ n * q ^ (3 * n) := by
    rw [mul_pow, neg_pow,
      show (q ^ 3) ^ n = q ^ (3 * n) by rw [pow_mul]]
  have hQ :
      (q ^ 2) ^ (n * (n - 1)) =
        q ^ (2 * (n * (n - 1))) :=
    (pow_mul q _ _).symm
  have hsign :
      (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, show n + n = 2 * n by omega, pow_mul]
    simp
  have hapower :
      a ^ (2 * n) * a ^ n = a ^ (3 * n) := by
    rw [← pow_add]
    congr 1
    omega
  have hqpower :
      q ^ (n * (n + 1)) * q ^ (3 * n) *
          q ^ (2 * (n * (n - 1))) =
        q ^ (3 * n * n + 2 * n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    cases n with
    | zero => simp
    | succ n =>
        simp only [Nat.succ_sub_one]
        ring
  calc
    ((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))) *
          (-a * q ^ 3) ^ n *
          (q ^ 2) ^ (n * (n - 1)) =
        (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (a ^ (2 * n) * a ^ n)) *
          (q ^ (n * (n + 1)) * q ^ (3 * n) *
            q ^ (2 * (n * (n - 1)))) := by
      rw [hneg, hQ]
      ring
    _ = a ^ (3 * n) * q ^ (3 * n * n + 2 * n) := by
      rw [hsign, hapower, hqpower]
      ring

/-- The factor `1-c*Q^(2n)` splits into the two linear factors used by the
printed right summand and the q-Pochhammer shift. -/
theorem endpointLinear_specialization
    (a q : ℂ) (n : ℕ) :
    1 - (a ^ 2 * q ^ 2) * (q ^ 2) ^ (2 * n) =
      (1 - a * q ^ (2 * n + 1)) *
        (1 + a * q ^ (2 * n + 1)) := by
  have hlinear :
      1 - a ^ 2 * q ^ 2 * (q ^ 2) ^ (2 * n) =
        (1 - a * q * (q ^ 2) ^ n) *
          (1 + a * q * (q ^ 2) ^ n) := by
    ring_nf
  calc
    1 - (a ^ 2 * q ^ 2) * (q ^ 2) ^ (2 * n) =
        (1 - a * q * (q ^ 2) ^ n) *
          (1 + a * q * (q ^ 2) ^ n) := by
      simpa [mul_assoc] using hlinear
    _ = (1 - a * q ^ (2 * n + 1)) *
        (1 + a * q ^ (2 * n + 1)) := by
      rw [show a * q * (q ^ 2) ^ n = a * q ^ (2 * n + 1) by rw [aq_squaredBase_pow]]

/-- The shifted finite products cancel to the global factor `1+a*q`. -/
theorem shiftedFinitePoch_cancel
    (a q : ℂ) (hden : DenominatorAdmissible a q) (n : ℕ) :
    Upstream.finiteQPoch (-a * q) (q ^ 2) n *
        (1 + a * q ^ (2 * n + 1)) *
        (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹ =
      1 + a * q := by
  have hb := shiftedDenominatorAdmissible a q hden n
  have hshift := finitePoch_shift_cancellation a q n
  calc
    Upstream.finiteQPoch (-a * q) (q ^ 2) n *
          (1 + a * q ^ (2 * n + 1)) *
          (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹ =
        ((1 + a * q ^ (2 * n + 1)) *
          Upstream.finiteQPoch (-a * q) (q ^ 2) n) *
          (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹ := by
      ring
    _ = ((1 + a * q) *
          Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n) *
          (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹ := by
      rw [← hshift]
    _ = (1 + a * q) *
        (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹) := by
      ring
    _ = 1 + a * q := by
      rw [mul_inv_cancel₀ hb, mul_one]

/-- Endpoint left summand = `(1+a*q)` times the printed left summand. -/
theorem endpointLeftTerm_eq_scaledLiteral
    (a q : ℂ) (hden : DenominatorAdmissible a q) (n : ℕ) :
    RogersFineReciprocalEndpoint.leftTerm
        (a ^ 2 * q ^ 2) (-a * q ^ 3) (q ^ 2) 0 n =
      (1 + a * q) * literalLeftTerm a q n := by
  have hs := one_add_aq_ne_zero a q hden
  rw [RogersFineReciprocalEndpoint.leftTerm,
    affineFirst_specialization, literalLeftTerm,
    finitePoch_succ_shift]
  simp only [div_eq_mul_inv]
  rw [mul_inv]
  have hcancel := mul_inv_cancel₀ hs
  calc
    ((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))) *
          (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹ =
        ((1 + a * q) * (1 + a * q)⁻¹) *
          (((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))) *
            (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹) := by
      rw [hcancel, one_mul]
    _ = (1 + a * q) *
        (((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))) *
          ((1 + a * q)⁻¹ *
            (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹)) := by
      ring

/-- Endpoint right summand = `(1+a*q)` times the printed right summand. -/
theorem endpointRightTerm_eq_scaledLiteral
    (a q : ℂ) (hden : DenominatorAdmissible a q) (n : ℕ) :
    RogersFineReciprocalEndpoint.rightTerm
        (a ^ 2 * q ^ 2) (-a * q ^ 3) (q ^ 2) 0 n =
      (1 + a * q) * literalRightTerm a q n := by
  rw [RogersFineReciprocalEndpoint.rightTerm,
    affineFirst_specialization, affineSecond_specialization]
  simp only [zero_mul]
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [inv_one, mul_one]
  rw [endpointLinear_specialization]
  calc
    _ =
        (((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))) *
          (-a * q ^ 3) ^ n *
          (q ^ 2) ^ (n * (n - 1))) *
          (1 - a * q ^ (2 * n + 1)) *
          (Upstream.finiteQPoch (-a * q) (q ^ 2) n *
            (1 + a * q ^ (2 * n + 1)) *
            (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹) := by
      ring
    _ =
        (a ^ (3 * n) * q ^ (3 * n * n + 2 * n)) *
          (1 - a * q ^ (2 * n + 1)) *
          (Upstream.finiteQPoch (-a * q) (q ^ 2) n *
            (1 + a * q ^ (2 * n + 1)) *
            (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n)⁻¹) := by
      rw [endpointMonomial_specialization]
    _ =
        (a ^ (3 * n) * q ^ (3 * n * n + 2 * n)) *
          (1 - a * q ^ (2 * n + 1)) *
          (1 + a * q) := by
      rw [shiftedFinitePoch_cancel a q hden n]
    _ = (1 + a * q) * literalRightTerm a q n := by
      unfold literalRightTerm
      ring

/-- Explicitly summable regrouping of the left endpoint series. -/
theorem endpointLeftSeries_eq_scaledLiteral
    (a q : ℂ) (hq : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    RogersFineReciprocalEndpoint.leftSeries
        (a ^ 2 * q ^ 2) (-a * q ^ 3) (q ^ 2) 0 =
      (1 + a * q) * literalLeftSeries a q := by
  have hsum := literalLeftTerm_summable a q hq hden
  rw [RogersFineReciprocalEndpoint.leftSeries, literalLeftSeries]
  calc
    (∑' n : ℕ,
        RogersFineReciprocalEndpoint.leftTerm
          (a ^ 2 * q ^ 2) (-a * q ^ 3) (q ^ 2) 0 n) =
        ∑' n : ℕ, (1 + a * q) * literalLeftTerm a q n :=
      tsum_congr (endpointLeftTerm_eq_scaledLiteral a q hden)
    _ = (1 + a * q) * ∑' n : ℕ, literalLeftTerm a q n :=
      hsum.tsum_mul_left (1 + a * q)

/-- Explicitly summable regrouping of the right endpoint series. -/
theorem endpointRightSeries_eq_scaledLiteral
    (a q : ℂ) (hq : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    RogersFineReciprocalEndpoint.rightSeries
        (a ^ 2 * q ^ 2) (-a * q ^ 3) (q ^ 2) 0 =
      (1 + a * q) * literalRightSeries a q := by
  have hsum := literalRightTerm_summable a q hq
  rw [RogersFineReciprocalEndpoint.rightSeries, literalRightSeries]
  calc
    (∑' n : ℕ,
        RogersFineReciprocalEndpoint.rightTerm
          (a ^ 2 * q ^ 2) (-a * q ^ 3) (q ^ 2) 0 n) =
        ∑' n : ℕ, (1 + a * q) * literalRightTerm a q n :=
      tsum_congr (endpointRightTerm_eq_scaledLiteral a q hden)
    _ = (1 + a * q) * ∑' n : ℕ, literalRightTerm a q n :=
      hsum.tsum_mul_left (1 + a * q)

/-! ## The degenerate base `q=0` -/

@[simp] theorem literalLeftSeries_zero (a : ℂ) :
    literalLeftSeries a 0 = 1 := by
  rw [literalLeftSeries, tsum_eq_single 0]
  · simp [literalLeftTerm]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexp : 0 < n * (n + 1) := by positivity
    have hpow : (0 : ℂ) ^ (n * (n + 1)) = 0 :=
      zero_pow (Nat.ne_of_gt hexp)
    unfold literalLeftTerm
    rw [hpow]
    ring

@[simp] theorem literalRightSeries_zero (a : ℂ) :
    literalRightSeries a 0 = 1 := by
  rw [literalRightSeries, tsum_eq_single 0]
  · simp [literalRightTerm]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexp : 0 < 3 * n * n + 2 * n := by positivity
    have hpow : (0 : ℂ) ^ (3 * n * n + 2 * n) = 0 :=
      zero_pow (Nat.ne_of_gt hexp)
    unfold literalRightTerm
    rw [hpow]
    ring

/-! ## Entry 9.5.1 -/

theorem identity
    (a q : ℂ) (hq : printedDomain a q)
    (hden : DenominatorAdmissible a q) :
    literalStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    rw [literalStatement, literalLeftSeries_zero, literalRightSeries_zero]
  · have hQ : ‖q ^ 2‖ < 1 :=
      norm_q_pow_lt_one a q hq 2 (by norm_num)
    have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hb :
        RogersFine.DenominatorAdmissible (-a * q ^ 3) (q ^ 2) :=
      shiftedDenominatorAdmissible a q hden
    have hend := endpointIdentity_unrestricted
      (a ^ 2 * q ^ 2) (-a * q ^ 3) (q ^ 2) hQ hQ0 hb
    rw [endpointLeftSeries_eq_scaledLiteral a q hq hden,
      endpointRightSeries_eq_scaledLiteral a q hq hden] at hend
    have hs := one_add_aq_ne_zero a q hden
    rw [literalStatement]
    exact mul_left_cancel₀ hs hend

/-- On the usual regular locus `|a*q| < 1`, every printed denominator is
automatically nonzero. -/
theorem regularLocus
    (a q : ℂ) (hq : printedDomain a q) (haq : ‖a * q‖ < 1) :
    DenominatorAdmissible a q := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    norm_q_pow_lt_one a q hq 2 (by norm_num)
  have hparam : ‖-a * q‖ < 1 := by
    simpa [show -a * q = -(a * q) by ring] using haq
  intro n
  exact finiteQPoch_ne_zero_of_norm_lt_one
    (-a * q) (q ^ 2) hparam hq2 (n + 1)

end

end RNotes.PartI.Chapter09.Entry_9_5_1


