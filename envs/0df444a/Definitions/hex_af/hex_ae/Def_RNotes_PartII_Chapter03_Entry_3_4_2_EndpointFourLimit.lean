-- Prove2me | Definitions.hex_af.hex_ae.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFourLimit
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFourLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:35:10.817907+00:00
-- url     : https://prove2.me/theorems/afaef866-9691-5267-b1da-e8c35e8848c8
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_EndpointFourLimit
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_EndpointFourLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_EndpointFourLimit of the rnote repository at 10f18208.

import Definitions.hex_9a.hex_bc.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFour
import Definitions.hex_ee.hex_07.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusBounds

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: fixed-index limit of the positive transformed endpoint

The positive Cauchy correction contains the apparently divergent product
`(Q^-N;Q)_n` together with the vanishing monomial
`(-a/q * Q^(N+2))^n`.  They must be combined before taking a limit.  After
extracting the constant factor `(-a/q * Q^2)^n`, their product is exactly
the polynomial deformation

```text
  (Q^-N;Q)_n (Q^N)^n = product_{k<n} (Q^N-Q^k).
```

This file records that division-free normalization, proves convergence for
each fixed nonnegative bilateral index, and identifies the endpoint
coefficient with the first source summand up to the central scalar.  No
interchange of a growing finite sum and a limit occurs at this layer.
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open Chapter02.LimitingSearsThomae

/-! ## Polynomial normalization of the reciprocal factor -/

/-- The positive numerator after the reciprocal q-Pochhammer and its
`Q^(N*n)` scale have been combined into a polynomial deformation.  Only the
two finite products with parameters `-aq` and `qQ^N` remain beside the
constant monomial `(-a/q*Q^2)^n`.
-/
noncomputable def entryEndpointFourPositiveDeformedNum
    (a q : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  inverseParameterDeformation Q (Q ^ N) n *
    Upstream.finiteQPoch (-a * q) Q n *
    Upstream.finiteQPoch (q * Q ^ N) Q n *
    (-a / q * Q ^ 2) ^ n

/-- The raw positive numerator equals its polynomially homogenized form.

The proof first splits `Q^(N+2)` into `Q^N Q^2`, then applies the finite
identity `(1/t;Q)_n t^n = ∏_{k<n}(t-Q^k)` at `t=Q^N`.  No q-Pochhammer
factor is cancelled, so the only hypothesis is `q != 0`, which makes the
geometric scale nonzero.
-/
theorem entryEndpointFourPositiveNum_eq_deformed
    (a q : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryEndpointFourPositiveNum a q N n =
      entryEndpointFourPositiveDeformedNum a q N n := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have hdeform := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N) hQN n
  have hinv : 1 / Q ^ N = Q⁻¹ ^ N := by rw [one_div, inv_pow]
  rw [hinv] at hdeform
  have hscale :
      (-a / q * Q ^ (N + 2)) ^ n =
        (Q ^ N) ^ n * (-a / q * Q ^ 2) ^ n := by
    rw [show Q ^ (N + 2) = Q ^ N * Q ^ 2 by rw [pow_add]]
    rw [mul_pow, mul_pow]
    ring
  unfold entryEndpointFourPositiveNum
    entryEndpointFourPositiveDeformedNum
  dsimp only
  change
    Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
          Upstream.finiteQPoch (-a * q) Q n *
          Upstream.finiteQPoch (q * Q ^ N) Q n *
          (-a / q * Q ^ (N + 2)) ^ n = _
  rw [hscale]
  calc
    Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
          Upstream.finiteQPoch (-a * q) Q n *
          Upstream.finiteQPoch (q * Q ^ N) Q n *
          ((Q ^ N) ^ n * (-a / q * Q ^ 2) ^ n) =
        (Upstream.finiteQPoch (Q⁻¹ ^ N) Q n * (Q ^ N) ^ n) *
          Upstream.finiteQPoch (-a * q) Q n *
          Upstream.finiteQPoch (q * Q ^ N) Q n *
          (-a / q * Q ^ 2) ^ n := by ring
    _ = inverseParameterDeformation Q (Q ^ N) n *
          Upstream.finiteQPoch (-a * q) Q n *
          Upstream.finiteQPoch (q * Q ^ N) Q n *
          (-a / q * Q ^ 2) ^ n := by rw [hdeform]

/-! ## Fixed-index endpoint -/

/-- The limiting positive correction before multiplying by the central
coefficient.  The signed triangular factor is the value of the deformation
at zero; the remaining finite products are precisely the static tails left
by the Cauchy split.
-/
noncomputable def entryEndpointFourPositiveLimitTerm
    (a q : ℂ) (n : ℕ) : ℂ :=
  let Q := q ^ 2
  ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2 *
      Upstream.finiteQPoch (-a * q) Q n *
      (-a / q * Q ^ 2) ^ n) /
    (Upstream.finiteQPoch (a * Q) Q n *
      Upstream.finiteQPoch (a * q * Q) Q n)

/-- The signed triangular endpoint and the residual Cauchy monomial combine
with the central factor `a*q` to give exactly the shifted quadratic weight
of the first source series.  This is the sign-and-exponent audit in a form
that later quotient arguments can reuse without expanding `Nat.choose`.
-/
theorem entryEndpointFourPositive_scalar_eq_sourceWeight
    (a q : ℂ) (n : ℕ) (hq : q ≠ 0) :
    (a * q) *
        (((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) *
          (-a / q * (q ^ 2) ^ 2) ^ n) =
      a ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
  have hc : -a / q * (q ^ 2) ^ 2 = -((a * q ^ 2) * q) := by
    field_simp [hq]
  have hsign :
      (-1 : ℂ) ^ n * (-((a * q ^ 2) * q)) ^ n =
        ((a * q ^ 2) * q) ^ n := by
    rw [← mul_pow]
    ring_nf
  have htheta :=
    Entry_3_4_1.quadraticWeight_eq_thetaNatTerm (a * q ^ 2) q n
  unfold thetaNatTerm at htheta
  have hqexp :
      q * (q ^ 2) ^ n * q ^ (n ^ 2) = q ^ ((n + 1) ^ 2) := by
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring,
      pow_add, pow_add, pow_one, ← pow_mul]
    ring
  calc
    (a * q) *
          (((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) *
            (-a / q * (q ^ 2) ^ 2) ^ n) =
        (a * q) *
          (((-1 : ℂ) ^ n * (-((a * q ^ 2) * q)) ^ n) *
            (q ^ 2) ^ Nat.choose n 2) := by rw [hc]; ring
    _ = (a * q) *
        (((a * q ^ 2) * q) ^ n *
          (q ^ 2) ^ Nat.choose n 2) := by rw [hsign]
    _ = (a * q) * ((a * q ^ 2) ^ n * q ^ (n ^ 2)) := by
      rw [htheta]
    _ = a ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
      rw [mul_pow]
      calc
        a * q * (a ^ n * (q ^ 2) ^ n * q ^ (n ^ 2)) =
            (a * a ^ n) * (q * (q ^ 2) ^ n * q ^ (n ^ 2)) := by ring
        _ = (a * a ^ n) * q ^ ((n + 1) ^ 2) := by rw [hqexp]
        _ = a ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
          rw [← pow_succ' a n]

/-- Splitting the odd source denominator into even and odd base-`q²`
factors, then shifting the odd factor once, gives the exact denominator of
the positive endpoint multiplied by `1-aq`.  This is a division-free parity
identity and remains valid at exceptional parameters.
-/
theorem sourceFirstDenominator_eq_endpointPositiveDen
    (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (a * q) q (2 * n + 1) =
      (1 - a * q) *
        (Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
          Upstream.finiteQPoch (a * q * (q ^ 2)) (q ^ 2) n) := by
  have hodd := Chapter01.Entry_1_7_2.finiteQPoch_odd (a * q) q n
  have hshift := finiteQPoch_parameter_shift (a * q) (q ^ 2) n
  have heven : (a * q) * q = a * (q ^ 2) := by ring
  have hoddStart : (a * q) * (q ^ 2) = a * q * (q ^ 2) := by ring
  rw [heven] at hodd
  rw [hoddStart] at hshift
  calc
    Upstream.finiteQPoch (a * q) q (2 * n + 1) =
        Upstream.finiteQPoch (a * q) (q ^ 2) n *
          Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
          (1 - a * q * (q ^ 2) ^ n) := hodd
    _ = Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
        ((1 - a * q * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (a * q) (q ^ 2) n) := by ring
    _ = Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
        ((1 - a * q) *
          Upstream.finiteQPoch (a * q * (q ^ 2)) (q ^ 2) n) := by
      rw [← hshift]
    _ = (1 - a * q) *
        (Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
          Upstream.finiteQPoch (a * q * (q ^ 2)) (q ^ 2) n) := by ring

/-- Multiplication by the central scalar `a*q/(1-a*q)` turns the positive
endpoint limit into the literal first summand of Entry 3.4.2.  Rewriting the
source denominator by the parity identity makes both sides the same
totalized quotient, so this algebraic bridge needs no product nonvanishing
beyond `q != 0` for the scalar exponent normalization.
-/
theorem entryEndpointFourPositiveLimitTerm_central_eq_firstTerm
    (a q : ℂ) (n : ℕ) (hq : q ≠ 0) :
    (a * q / (1 - a * q)) *
        entryEndpointFourPositiveLimitTerm a q n =
      firstTerm a q n := by
  have hsplit := sourceFirstDenominator_eq_endpointPositiveDen a q n
  let S : ℂ :=
    ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) *
      (-a / q * (q ^ 2) ^ 2) ^ n
  let P : ℂ := Upstream.finiteQPoch (-a * q) (q ^ 2) n
  let B : ℂ := Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n
  let C : ℂ := Upstream.finiteQPoch (a * q * (q ^ 2)) (q ^ 2) n
  have hlimit : entryEndpointFourPositiveLimitTerm a q n =
      S * P / (B * C) := by
    unfold entryEndpointFourPositiveLimitTerm
    dsimp only
    dsimp [S, P, B, C]
    ring
  have hsourceTerm : firstTerm a q n =
      P / ((1 - a * q) * (B * C)) *
        (a ^ (n + 1) * q ^ ((n + 1) ^ 2)) := by
    unfold firstTerm
    rw [hsplit]
    dsimp [P, B, C]
    ring
  rw [hlimit, hsourceTerm]
  simp only [div_eq_mul_inv, mul_inv]
  have hweight' : (a * q) * S =
      a ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
    dsimp [S]
    exact entryEndpointFourPositive_scalar_eq_sourceWeight a q n hq
  calc
    (a * q * (1 - a * q)⁻¹) * (S * P * (B⁻¹ * C⁻¹)) =
        ((1 - a * q)⁻¹ * (B⁻¹ * C⁻¹) * P) * ((a * q) * S) := by
          ring
    _ = ((1 - a * q)⁻¹ * (B⁻¹ * C⁻¹) * P) *
        (a ^ (n + 1) * q ^ ((n + 1) ^ 2)) := by rw [hweight']
    _ = P * ((1 - a * q)⁻¹ * (B⁻¹ * C⁻¹)) *
        (a ^ (n + 1) * q ^ ((n + 1) ^ 2)) := by ring

/-- For every fixed nonnegative centered index, the positive transformed
correction converges to its signed-triangular endpoint.  Continuity of the
finite q-Pochhammer in its parameter sends both moving products to one;
the reciprocal family is handled only through the polynomial deformation.
-/
theorem tendsto_entryEndpointFourPositiveCorrection
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (n : ℕ)
    (hdenA : Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n ≠ 0)
    (hdenAq :
      Upstream.finiteQPoch (a * q * (q ^ 2)) (q ^ 2) n ≠ 0) :
    Tendsto (fun N : ℕ => entryEndpointFourPositiveCorrection a q N n)
      atTop (𝓝 (entryEndpointFourPositiveLimitTerm a q n)) := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hdeform := tendsto_inverseParameterDeformation_qpow Q hQ n
  have hqtail := tendsto_finiteQPoch_parameter_qpow q Q hQ n
  have hQtail := tendsto_finiteQPoch_parameter_qpow Q Q hQ n
  have hnum : Tendsto
      (fun N : ℕ => entryEndpointFourPositiveDeformedNum a q N n)
      atTop
      (𝓝 (((-1 : ℂ) ^ n * Q ^ Nat.choose n 2) *
        Upstream.finiteQPoch (-a * q) Q n * 1 *
        (-a / q * Q ^ 2) ^ n)) := by
    simpa [entryEndpointFourPositiveDeformedNum, Q] using
      (((hdeform.mul_const (Upstream.finiteQPoch (-a * q) Q n)).mul
        hqtail).mul_const ((-a / q * Q ^ 2) ^ n))
  have hden : Tendsto
      (fun N : ℕ => entryEndpointFourPositiveDen a q N n)
      atTop
      (𝓝 (1 * Upstream.finiteQPoch (a * Q) Q n *
        Upstream.finiteQPoch (a * q * Q) Q n)) := by
    simpa [entryEndpointFourPositiveDen, Q, pow_succ'] using
      ((hQtail.mul_const (Upstream.finiteQPoch (a * Q) Q n)).mul_const
        (Upstream.finiteQPoch (a * q * Q) Q n))
  have ht := hnum.div hden (by
    dsimp [Q] at hdenA hdenAq ⊢
    simpa only [one_mul] using mul_ne_zero hdenA hdenAq)
  have hevent :
      (fun N : ℕ => entryEndpointFourPositiveCorrection a q N n) =ᶠ[atTop]
        (fun N : ℕ =>
          entryEndpointFourPositiveDeformedNum a q N n /
            entryEndpointFourPositiveDen a q N n) := by
    filter_upwards with N
    unfold entryEndpointFourPositiveCorrection
    rw [entryEndpointFourPositiveNum_eq_deformed a q N n hq]
  have ht' := ht.congr' hevent.symm
  simpa [entryEndpointFourPositiveLimitTerm, Q] using ht'

/-- Source denominator admissibility supplies the two static endpoint tails
needed by the raw limit theorem.  The proof extracts their nonvanishing from
the exact odd-denominator parity split, so the public corollary introduces
no endpoint-specific regularity assumption.
-/
theorem tendsto_entryEndpointFourPositiveCorrection_of_source
    (a q : ℂ) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q) (n : ℕ) :
    Tendsto (fun N : ℕ => entryEndpointFourPositiveCorrection a q N n)
      atTop (𝓝 (entryEndpointFourPositiveLimitTerm a q n)) := by
  have hsplit := sourceFirstDenominator_eq_endpointPositiveDen a q n
  have hsplitNe :
      (1 - a * q) *
        (Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
          Upstream.finiteQPoch (a * q * (q ^ 2)) (q ^ 2) n) ≠ 0 := by
    rw [← hsplit]
    exact hden.1 n
  have htails := right_ne_zero_of_mul hsplitNe
  exact tendsto_entryEndpointFourPositiveCorrection a q hq hsource.1 n
    (left_ne_zero_of_mul htails) (right_ne_zero_of_mul htails)

/-- After the central scalar is restored, the positive fixed-index endpoint
converges directly to the first source summand.  This is the exact local
bridge needed before a dominated-convergence argument can pass from fixed
indices to the positive half-series.
-/
theorem tendsto_entryEndpointFourPositiveCorrection_central
    (a q : ℂ) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        (a * q / (1 - a * q)) *
          entryEndpointFourPositiveCorrection a q N n)
      atTop (𝓝 (firstTerm a q n)) := by
  have hconst : Tendsto
      (fun _ : ℕ => a * q / (1 - a * q)) atTop
      (𝓝 (a * q / (1 - a * q))) := tendsto_const_nhds
  have ht := hconst.mul
    (tendsto_entryEndpointFourPositiveCorrection_of_source
      a q hq hsource hden n)
  simpa only [
    entryEndpointFourPositiveLimitTerm_central_eq_firstTerm a q n hq] using ht

/-! ## Factorization through the generic Cauchy correction -/

/-- After the polynomial deformation, the positive correction has the
same three N-dependent factors as Entry 3.4.1's left-positive correction
at `t=0`.  This allows the uniform bounds from Entry 3.4.1 to transfer
directly.
-/
theorem entryEndpointFourPositiveCorrection_eq_mul_correction
    (a q : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryEndpointFourPositiveCorrection a q N n =
      entryEndpointFourPositiveLimitTerm a q n *
        Entry_3_4_1.cauchyLeftPositiveCorrection a q 0 N n := by
  have hQ : (q ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 hq
  have hQN : (q ^ 2 : ℂ) ^ N ≠ 0 := pow_ne_zero N hQ
  have hdeform :=
    Chapter02.LimitingSearsThomae.finitePoch_inv_mul_pow_eq_deformation
      (q ^ 2) ((q ^ 2) ^ N) hQN n
  unfold entryEndpointFourPositiveCorrection
  rw [entryEndpointFourPositiveNum_eq_deformed a q N n hq]
  unfold entryEndpointFourPositiveDeformedNum
    entryEndpointFourPositiveDen
    entryEndpointFourPositiveLimitTerm
    Entry_3_4_1.cauchyLeftPositiveCorrection
  dsimp only
  simp only [mul_zero, zero_mul, zero_div,
    Chapter02.LimitingSearsThomae.inverseParameterDeformation_at_zero]
  have hsign : ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero _ hQ)
  field_simp [hsign]

/-! ## Dominated convergence for the positive half -/

/-- The positive radius term: the central-scalar-weighted endpoint correction
at fixed index `n`, extended with zero outside the Cauchy triangle `n ≤ N`.
-/
noncomputable def positiveRadiusTerm (a q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then
    (a * q / (1 - a * q)) *
      entryEndpointFourPositiveCorrection a q N n
  else 0

/-- For each fixed `n`, the positive radius term converges to `firstTerm n`.
-/
theorem tendsto_positiveRadiusTerm
    (a q : ℂ) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q) (n : ℕ) :
    Tendsto (fun N : ℕ => positiveRadiusTerm a q N n)
      atTop (nhds (firstTerm a q n)) := by
  have ht := tendsto_entryEndpointFourPositiveCorrection_central
    a q hq hsource hden n
  apply ht.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  simp [positiveRadiusTerm, hN]

/-- The positive radius terms are uniformly bounded by `C * ‖firstTerm n‖`,
using the factorization through Entry 3.4.1's correction bounds.
-/
theorem tendsto_positiveRadiusSum
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        (a * q / (1 - a * q)) *
          entryEndpointFourPositiveCorrection a q N n)
      atTop (nhds (firstSeries a q)) := by
  have hqn := hsource.1
  obtain ⟨C, hC0, hC⟩ :=
    Entry_3_4_1.exists_cauchyLeftPositiveCorrection_zero_norm_bound
      a q hq hqn
  have hfirst := firstTerm_summable hsource hden
  have hbound : Summable (fun n : ℕ => C * ‖firstTerm a q n‖) :=
    hfirst.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖positiveRadiusTerm a q N n‖ ≤ C * ‖firstTerm a q n‖ :=
    Eventually.of_forall fun N n => by
      by_cases hn : n ≤ N
      · rw [positiveRadiusTerm, if_pos hn,
          entryEndpointFourPositiveCorrection_eq_mul_correction a q N n hq,
          show (a * q / (1 - a * q)) *
            (entryEndpointFourPositiveLimitTerm a q n *
              Entry_3_4_1.cauchyLeftPositiveCorrection a q 0 N n) =
            firstTerm a q n *
              Entry_3_4_1.cauchyLeftPositiveCorrection a q 0 N n from by
            rw [← entryEndpointFourPositiveLimitTerm_central_eq_firstTerm
              a q n hq]; ring,
          norm_mul]
        calc
          ‖firstTerm a q n‖ *
                ‖Entry_3_4_1.cauchyLeftPositiveCorrection a q 0 N n‖ ≤
              ‖firstTerm a q n‖ * C :=
            mul_le_mul_of_nonneg_left (hC N n hn) (norm_nonneg _)
          _ = C * ‖firstTerm a q n‖ := mul_comm _ _
      · rw [positiveRadiusTerm, if_neg hn, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_positiveRadiusTerm a q hq hsource hden)
    hdominated
  have hfinite (N : ℕ) :
      (∑' n : ℕ, positiveRadiusTerm a q N n) =
        ∑ n ∈ Finset.range (N + 1),
          (a * q / (1 - a * q)) *
            entryEndpointFourPositiveCorrection a q N n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [positiveRadiusTerm, if_pos]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    · intro n hn
      rw [positiveRadiusTerm, if_neg]
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
  unfold firstSeries
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

end RNotes.PartII.Chapter03.Entry_3_4_2


