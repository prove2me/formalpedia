-- Prove2me | Definitions.hex_6b.hex_fb.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Finite
-- name    : RNotes_PartII_Chapter04_Entry_4_3_1_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:28:02.750872+00:00
-- url     : https://prove2.me/theorems/6bfbbe56-a94f-5120-9d60-29124b7a8ee9
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_1_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_1_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 134 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_1_Finite of the rnote repository at 163a232e.

import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Definitions.hex_9e.hex_e0.Def_RNotes_Foundation_VWPContinuation

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite algebra for Entry 4.3.1

This file isolates the elementary finite-product identities needed by the
Bailey-pair certificate. It imports neither Watson's transformation nor
analytic infinite products.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_1

open RNotes

/-- Reversing a finite q-Pochhammer product. The proof is factorwise and uses
only nonvanishing of the two parameters that are explicitly inverted. -/
theorem finiteQPoch_reverse
    (x q : ℂ) (hx : x ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (x * q⁻¹ ^ n) q n =
      (-x) ^ n * q⁻¹ ^ (n * (n + 1) / 2) *
        Upstream.finiteQPoch (q / x) q n := by
  rw [finiteQPoch_eq_prod_range,
    ← Finset.prod_range_reflect
      (fun k => 1 - (x * q⁻¹ ^ n) * q ^ k) n]
  rw [finiteQPoch_eq_prod_range]
  have hfactor : ∀ k ∈ Finset.range n,
      1 - (x * q⁻¹ ^ n) * q ^ (n - 1 - k) =
        ((-x) * q⁻¹ ^ (k + 1)) *
          (1 - (q / x) * q ^ k) := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hkn : k + 1 ≤ n := by omega
    have hsplit : n = (k + 1) + (n - 1 - k) := by omega
    have hcancel :
        q⁻¹ ^ (n - 1 - k) * q ^ (n - 1 - k) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (n - 1 - k) hq)]
    have hpower :
        q⁻¹ ^ n * q ^ (n - 1 - k) = q⁻¹ ^ (k + 1) := by
      rw [hsplit, pow_add]
      have hexp :
          k + 1 + (n - 1 - k) - 1 - k = n - 1 - k := by
        omega
      rw [hexp, mul_assoc, hcancel, mul_one]
    rw [show x * q⁻¹ ^ n * q ^ (n - 1 - k) =
        x * (q⁻¹ ^ n * q ^ (n - 1 - k)) by ring, hpower]
    rw [pow_succ]
    field_simp [hx, hq]
    have hkinv : q ^ k * q⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
    simp only [one_div]
    calc
      q - x * q⁻¹ ^ k =
          q * (q ^ k * q⁻¹ ^ k) - x * q⁻¹ ^ k := by
        rw [hkinv]
        ring
      _ = -(q⁻¹ ^ k * (x - q * q ^ k)) := by ring
  calc
    ∏ k ∈ Finset.range n,
        (1 - (x * q⁻¹ ^ n) * q ^ (n - 1 - k)) =
      ∏ k ∈ Finset.range n,
        (((-x) * q⁻¹ ^ (k + 1)) *
          (1 - (q / x) * q ^ k)) := by
      exact Finset.prod_congr rfl hfactor
    _ = (∏ k ∈ Finset.range n, ((-x) * q⁻¹ ^ (k + 1))) *
        ∏ k ∈ Finset.range n, (1 - (q / x) * q ^ k) := by
      rw [Finset.prod_mul_distrib]
    _ = (-x) ^ n * q⁻¹ ^ (n * (n + 1) / 2) *
        ∏ k ∈ Finset.range n, (1 - (q / x) * q ^ k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      congr 1
      calc
        ∑ k ∈ Finset.range n, (k + 1) =
            (∑ k ∈ Finset.range n, k) + n := by
          simp [Finset.sum_add_distrib]
        _ = ∑ k ∈ Finset.range (n + 1), k := by
          rw [Finset.sum_range_succ]
        _ = (n + 1) * n / 2 := Finset.sum_range_id (n + 1)
        _ = n * (n + 1) / 2 := by rw [Nat.mul_comm]

private theorem triangular_two_mul (j : ℕ) :
    2 * j * (2 * j + 1) / 2 = j * (2 * j + 1) := by
  rw [show 2 * j * (2 * j + 1) =
      2 * (j * (2 * j + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

private theorem reverseExponent_eq
    (N j : ℕ) (hNj : 2 * j ≤ N) :
    (N - 2 * j) * (2 * j) + j * (2 * j + 1) =
      2 * j * N - j * (2 * j - 1) := by
  cases j with
  | zero =>
      simp
  | succ k =>
      have hN :
          (N - 2 * (k + 1)) + 2 * (k + 1) = N :=
        Nat.sub_add_cancel hNj
      have hminus : 2 * (k + 1) - 1 = 2 * k + 1 := by
        omega
      have hpoly :
          ((N - 2 * (k + 1)) * (2 * (k + 1)) +
              (k + 1) * (2 * (k + 1) + 1)) +
              (k + 1) * (2 * k + 1) =
            2 * (k + 1) * N := by
        calc
          _ = 2 * (k + 1) *
              ((N - 2 * (k + 1)) + 2 * (k + 1)) := by
                ring
          _ = 2 * (k + 1) * N := by rw [hN]
      have hsub :
          (k + 1) * (2 * k + 1) ≤ 2 * (k + 1) * N := by
        rw [← hpoly]
        omega
      rw [hminus]
      symm
      exact (Nat.sub_eq_iff_eq_add hsub).2 hpoly.symm

/-- Denominator-cleared reversal of the last `2*j` Euler factors. This is
valid even when the untouched prefix vanishes. -/
theorem finiteEuler_ratio_reverse_even_cleared
    (q : ℂ) (hq : q ≠ 0) (N j : ℕ) (hNj : 2 * j ≤ N) :
    Upstream.finiteQPoch q q N =
      Upstream.finiteQPoch q q (N - 2 * j) *
        (q ^ (2 * j * N - j * (2 * j - 1)) *
          Upstream.finiteQPoch (q⁻¹ ^ N) q (2 * j)) := by
  let d : ℕ := N - 2 * j
  let E : ℕ := 2 * j * N - j * (2 * j - 1)
  let x : ℂ := q⁻¹ ^ d
  have hsum : d + 2 * j = N := by
    dsimp [d]
    exact Nat.sub_add_cancel hNj
  have hx : x ≠ 0 := by
    dsimp [x]
    exact pow_ne_zero d (inv_ne_zero hq)
  have hrev := finiteQPoch_reverse x q hx hq (2 * j)
  have hparam : x * q⁻¹ ^ (2 * j) = q⁻¹ ^ N := by
    dsimp [x, d]
    rw [← pow_add, Nat.sub_add_cancel hNj]
  have htailParam : q / x = q ^ (d + 1) := by
    dsimp [x]
    rw [inv_pow, div_inv_eq_mul, pow_succ']
  have hneg : (-x) ^ (2 * j) = x ^ (2 * j) := by
    calc
      (-x) ^ (2 * j) = ((-x) ^ 2) ^ j := by rw [pow_mul]
      _ = (x ^ 2) ^ j := by
        congr 1
        ring
      _ = x ^ (2 * j) := by rw [← pow_mul]
  have htri :
      2 * j * (2 * j + 1) / 2 = j * (2 * j + 1) :=
    triangular_two_mul j
  have hexp :
      d * (2 * j) + j * (2 * j + 1) = E := by
    dsimp [d, E]
    exact reverseExponent_eq N j hNj
  have hpref :
      (-x) ^ (2 * j) *
          q⁻¹ ^ (2 * j * (2 * j + 1) / 2) =
        q⁻¹ ^ E := by
    rw [hneg]
    dsimp [x]
    rw [← pow_mul, htri, ← pow_add, hexp]
  rw [hparam, hpref, htailParam] at hrev
  have hcancel : q ^ E * q⁻¹ ^ E = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  have hscaled :
      q ^ E * Upstream.finiteQPoch (q⁻¹ ^ N) q (2 * j) =
        Upstream.finiteQPoch (q ^ (d + 1)) q (2 * j) := by
    calc
      q ^ E * Upstream.finiteQPoch (q⁻¹ ^ N) q (2 * j) =
          q ^ E *
            (q⁻¹ ^ E *
              Upstream.finiteQPoch (q ^ (d + 1)) q (2 * j)) := by
        rw [hrev]
      _ = (q ^ E * q⁻¹ ^ E) *
          Upstream.finiteQPoch (q ^ (d + 1)) q (2 * j) := by
        ring
      _ = Upstream.finiteQPoch (q ^ (d + 1)) q (2 * j) := by
        rw [hcancel, one_mul]
  have hsplit := finiteQPoch_add q q d (2 * j)
  have hshift : q * q ^ d = q ^ (d + 1) := by
    rw [pow_succ']
  rw [hsum, hshift] at hsplit
  calc
    Upstream.finiteQPoch q q N =
        Upstream.finiteQPoch q q d *
          Upstream.finiteQPoch (q ^ (d + 1)) q (2 * j) := hsplit
    _ = Upstream.finiteQPoch q q d *
        (q ^ E * Upstream.finiteQPoch (q⁻¹ ^ N) q (2 * j)) := by
      rw [hscaled]

/-- The quotient form requires exactly the nonvanishing of the prefix being
divided out; it is not valid under totalized division without this premise. -/
theorem finiteEuler_ratio_reverse_even
    (q : ℂ) (hq : q ≠ 0) (N j : ℕ) (hNj : 2 * j ≤ N)
    (hprefix : Upstream.finiteQPoch q q (N - 2 * j) ≠ 0) :
    Upstream.finiteQPoch q q N /
        Upstream.finiteQPoch q q (N - 2 * j) =
      q ^ (2 * j * N - j * (2 * j - 1)) *
        Upstream.finiteQPoch (q⁻¹ ^ N) q (2 * j) := by
  rw [finiteEuler_ratio_reverse_even_cleared q hq N j hNj]
  exact mul_div_cancel_left₀ _ hprefix

/-! ## Homogeneous fixed-parameter recurrence -/

/-- The product of the moving coefficients in the fixed-parameter finite
sum. It is kept as a polynomial rather than a quotient denominator. -/
noncomputable def fixedBProduct
    (A B r : ℂ) (m : ℕ) : ℂ :=
  ∏ k ∈ Finset.range m, (B - A * r ^ (k + 1))

@[simp] theorem fixedBProduct_zero (A B r : ℂ) :
    fixedBProduct A B r 0 = 1 := by
  simp [fixedBProduct]

theorem fixedBProduct_succ
    (A B r : ℂ) (m : ℕ) :
    fixedBProduct A B r (m + 1) =
      fixedBProduct A B r m * (B - A * r ^ (m + 1)) := by
  unfold fixedBProduct
  rw [Finset.prod_range_succ]

theorem numeratorPoch_succ
    (A r : ℂ) (m : ℕ) :
    Upstream.finiteQPoch (A * r) r (m + 1) =
      Upstream.finiteQPoch (A * r) r m *
        (1 - A * r ^ (m + 1)) := by
  rw [Upstream.finiteQPoch_succ, pow_succ']
  ring

/-- A cleared first-order recurrence determines the fixed-parameter sum
without ever dividing by the moving factor `B-A*r^(m+1)`. -/
theorem fixedB_recurrence_polynomial
    (A B r : ℂ) (S : ℕ → ℂ)
    (hS0 : S 0 = 1)
    (hrec : ∀ m : ℕ,
      (B - A * r ^ (m + 1)) * S (m + 1) =
        B * (1 - A * r ^ (m + 1)) * S m) :
    ∀ m : ℕ,
      fixedBProduct A B r m * S m =
        B ^ m * Upstream.finiteQPoch (A * r) r m := by
  intro m
  induction m with
  | zero =>
      simp [hS0]
  | succ m ih =>
      rw [fixedBProduct_succ, numeratorPoch_succ, pow_succ]
      calc
        fixedBProduct A B r m *
              (B - A * r ^ (m + 1)) * S (m + 1) =
            fixedBProduct A B r m *
              ((B - A * r ^ (m + 1)) * S (m + 1)) := by ring
        _ = fixedBProduct A B r m *
              (B * (1 - A * r ^ (m + 1)) * S m) := by
            rw [hrec m]
        _ = B * (1 - A * r ^ (m + 1)) *
              (fixedBProduct A B r m * S m) := by ring
        _ = B * (1 - A * r ^ (m + 1)) *
              (B ^ m * Upstream.finiteQPoch (A * r) r m) := by
            rw [ih]
        _ = B ^ m * B *
              (Upstream.finiteQPoch (A * r) r m *
                (1 - A * r ^ (m + 1))) := by ring

/-! ## Denominator-free Bailey-pair certificate -/

/-- Numerator of the even coefficient in the Bailey pair relative to
`A = a*q`. -/
noncomputable def entry431EvenAlphaNumerator
    (a q : ℂ) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j *
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
      (a * q) (q ^ 2) j *
    a ^ j * q ^ (3 * j ^ 2)

/-- The unused suffix of the even Euler product after the `j`th Bailey
coefficient is inserted into an outer sum of half-length `M`. -/
noncomputable def alphaEulerTail (q : ℂ) (M j : ℕ) : ℂ :=
  Upstream.finiteQPoch ((q ^ 2) ^ (j + 1)) (q ^ 2) (M - j)

/-- Complementary base-q Euler factors in the cleared Bailey kernel. -/
noncomputable def baileyQTail (q : ℂ) (N j : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ (N - 2 * j + 1)) q (2 * j)

/-- Complementary base-q `a`-factors in the cleared Bailey kernel. -/
noncomputable def baileyATail
    (a q : ℂ) (N M j : ℕ) : ℂ :=
  Upstream.finiteQPoch
    ((a * q ^ 2) * q ^ (N + 2 * j)) q (2 * (M - j))

noncomputable def clearedBaileyTerm
    (a q : ℂ) (N M j : ℕ) : ℂ :=
  entry431EvenAlphaNumerator a q j *
    alphaEulerTail q M j *
    baileyQTail q N j *
    baileyATail a q N M j

noncomputable def clearedBaileySum
    (a q : ℂ) (N M : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (M + 1), clearedBaileyTerm a q N M j

@[simp] theorem clearedBaileySum_zero (a q : ℂ) :
    clearedBaileySum a q 0 0 = 1 := by
  simp [clearedBaileySum, clearedBaileyTerm, entry431EvenAlphaNumerator,
    alphaEulerTail, baileyQTail, baileyATail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]

/-- The first nontrivial even outer index checks the sign and `q^3`
normalization of the Bailey coefficient. -/
theorem clearedBailey_even_one (a q : ℂ) :
    clearedBaileySum a q 2 1 =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) 1 *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) 2 := by
  norm_num [clearedBaileySum, clearedBaileyTerm, entry431EvenAlphaNumerator,
    alphaEulerTail, baileyQTail, baileyATail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
    Upstream.finiteQPoch, Finset.sum_range_succ]
  ring

/-- The first nontrivial odd outer index detects the one-power shift in both
complementary base-q tails. -/
theorem clearedBailey_odd_one (a q : ℂ) :
    clearedBaileySum a q 3 1 =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) 1 *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) 2 := by
  norm_num [clearedBaileySum, clearedBaileyTerm, entry431EvenAlphaNumerator,
    alphaEulerTail, baileyQTail, baileyATail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
    Upstream.finiteQPoch, Finset.sum_range_succ]
  ring

/-! ## Polynomial fixed-parameter telescope -/

/-- Homogeneous replacement for the reciprocal terminating parameter. -/
private noncomputable def reverseEulerBlock
    (r : ℂ) (m j : ℕ) : ℂ :=
  ∏ k ∈ Finset.range j, (r ^ m - r ^ k)

/-- The moving fixed-parameter suffix is retained as a polynomial product. -/
private noncomputable def fixedBProductTail
    (A B r : ℂ) (m j : ℕ) : ℂ :=
  ∏ k ∈ Finset.range (m - j),
    (B - A * r ^ (j + k + 1))

private noncomputable def fixedBClearedTerm
    (A B r : ℂ) (m j : ℕ) : ℂ :=
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation A r j *
    Upstream.finiteQPoch B r j *
    (-1 : ℂ) ^ j * r ^ Nat.choose j 2 *
    A ^ j * r ^ j *
    reverseEulerBlock r m j *
    fixedBProductTail A B r m j *
    Upstream.finiteQPoch (r ^ (j + 1)) r (m - j) *
    Upstream.finiteQPoch (A * r ^ (m + j + 1)) r (m - j)

private noncomputable def fixedBClearedSum
    (A B r : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), fixedBClearedTerm A B r m j

private def fixedBStepFactor (A B r : ℂ) (m : ℕ) : ℂ :=
  B * (1 - r ^ (m + 1)) *
    (1 - A * r ^ (2 * m + 1)) *
    (1 - A * r ^ (2 * m + 2))

/-- The telescope carry is polynomial: all apparent Gosper denominators
have already been absorbed into finite-product factors. -/
private noncomputable def fixedBClearedCarry
    (A B r : ℂ) (m : ℕ) : ℕ → ℂ
  | 0 => 0
  | j + 1 =>
      (-1 : ℂ) ^ (j + 1) *
        r ^ Nat.choose (j + 1) 2 *
        A ^ (j + 1) * r ^ (m + j + 1) *
        Upstream.finiteQPoch (A * r) r j *
        Upstream.finiteQPoch B r (j + 1) *
        reverseEulerBlock r m j *
        fixedBProductTail A B r m j *
        Upstream.finiteQPoch (r ^ (j + 1)) r (m + 1 - j) *
        Upstream.finiteQPoch
          (A * r ^ (m + j + 2)) r (m + 1 - j)

@[simp] private theorem reverseEulerBlock_zero (r : ℂ) (m : ℕ) :
    reverseEulerBlock r m 0 = 1 := by
  simp [reverseEulerBlock]

private theorem reverseEulerBlock_succ (r : ℂ) (m j : ℕ) :
    reverseEulerBlock r m (j + 1) =
      reverseEulerBlock r m j * (r ^ m - r ^ j) := by
  simp [reverseEulerBlock, Finset.prod_range_succ]

private theorem fixedBProductTail_outer_succ
    (A B r : ℂ) (m j : ℕ) (hj : j ≤ m) :
    fixedBProductTail A B r (m + 1) j =
      fixedBProductTail A B r m j *
        (B - A * r ^ (m + 1)) := by
  unfold fixedBProductTail
  rw [show m + 1 - j = (m - j) + 1 by omega,
    Finset.prod_range_succ]
  rw [show j + (m - j) + 1 = m + 1 by omega]

private theorem fixedBProductTail_head
    (A B r : ℂ) (m j : ℕ) (hj : j < m) :
    fixedBProductTail A B r m j =
      (B - A * r ^ (j + 1)) *
        fixedBProductTail A B r m (j + 1) := by
  unfold fixedBProductTail
  rw [show m - j = (m - (j + 1)) + 1 by omega]
  rw [Finset.prod_range_succ']
  have hprod :
      (∏ k ∈ Finset.range (m - (j + 1)),
          (B - A * r ^ (j + (k + 1) + 1))) =
        ∏ k ∈ Finset.range (m - (j + 1)),
          (B - A * r ^ (j + 1 + k + 1)) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [show j + (k + 1) + 1 = j + 1 + k + 1 by omega]
  rw [hprod]
  ring

private theorem finiteQPoch_movingTail_outer_succ
    (c r : ℂ) (m j : ℕ) (hj : j ≤ m) :
    Upstream.finiteQPoch (c * r ^ (j + 1)) r (m + 1 - j) =
      Upstream.finiteQPoch (c * r ^ (j + 1)) r (m - j) *
        (1 - c * r ^ (m + 1)) := by
  rw [show m + 1 - j = (m - j) + 1 by omega,
    Upstream.finiteQPoch_succ]
  congr 2
  rw [show c * r ^ (j + 1) * r ^ (m - j) =
      c * (r ^ (j + 1) * r ^ (m - j)) by ring,
    ← pow_add]
  congr 2
  omega

private theorem finiteQPoch_movingATail_outer_succ
    (A r : ℂ) (m j : ℕ) (hj : j ≤ m) :
    (1 - A * r ^ (m + j + 1)) *
        Upstream.finiteQPoch (A * r ^ (m + j + 2)) r (m + 1 - j) =
      Upstream.finiteQPoch (A * r ^ (m + j + 1)) r (m - j) *
        (1 - A * r ^ (2 * m + 1)) *
        (1 - A * r ^ (2 * m + 2)) := by
  have hshift := finiteQPoch_parameter_shift
    (A * r ^ (m + j + 1)) r (m + 1 - j)
  have hfirst :
      A * r ^ (m + j + 1) * r = A * r ^ (m + j + 2) := by
    rw [pow_succ']
    ring
  have hlast :
      A * r ^ (m + j + 1) * r ^ (m + 1 - j) =
        A * r ^ (2 * m + 2) := by
    rw [show A * r ^ (m + j + 1) * r ^ (m + 1 - j) =
        A * (r ^ (m + j + 1) * r ^ (m + 1 - j)) by ring,
      ← pow_add]
    congr 2
    omega
  rw [hfirst, hlast] at hshift
  rw [show m + 1 - j = (m - j) + 1 by omega,
    Upstream.finiteQPoch_succ] at hshift
  rw [Upstream.finiteQPoch_succ] at hshift
  have hnewlast :
      A * r ^ (m + j + 2) * r ^ (m - j) =
        A * r ^ (2 * m + 2) := by
    rw [show A * r ^ (m + j + 2) * r ^ (m - j) =
        A * (r ^ (m + j + 2) * r ^ (m - j)) by ring,
      ← pow_add]
    congr 2
    omega
  have hpenultimate :
      A * r ^ (m + j + 1) * r ^ (m - j) =
        A * r ^ (2 * m + 1) := by
    rw [show A * r ^ (m + j + 1) * r ^ (m - j) =
        A * (r ^ (m + j + 1) * r ^ (m - j)) by ring,
      ← pow_add]
    congr 2
    omega
  rw [hnewlast, hpenultimate] at hshift
  rw [show m + 1 - j = (m - j) + 1 by omega,
    Upstream.finiteQPoch_succ, hnewlast]
  linear_combination hshift

private theorem choose_two_succ (j : ℕ) :
    Nat.choose (j + 1) 2 = Nat.choose j 2 + j := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

private theorem six_choose_two_add_three (j : ℕ) :
    6 * Nat.choose j 2 + 3 * j = 3 * j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [choose_two_succ]
      calc
        6 * (Nat.choose j 2 + j) + 3 * (j + 1) =
            (6 * Nat.choose j 2 + 3 * j) + (6 * j + 3) := by ring
        _ = 3 * j ^ 2 + (6 * j + 3) := by rw [ih]
        _ = 3 * (j + 1) ^ 2 := by ring

private theorem reverseEulerBlock_eq_tail
    (r : ℂ) (m j : ℕ) (hj : j ≤ m) :
    reverseEulerBlock r m j =
      (-1 : ℂ) ^ j * r ^ Nat.choose j 2 *
        Upstream.finiteQPoch (r ^ (m - j + 1)) r j := by
  induction j with
  | zero => simp [reverseEulerBlock]
  | succ j ih =>
      have hjm : j ≤ m := by omega
      have hdiff :
          r ^ m - r ^ j = -r ^ j * (1 - r ^ (m - j)) := by
        rw [show r ^ m = r ^ j * r ^ (m - j) by
          rw [← pow_add, Nat.add_sub_of_le hjm]]
        ring
      have hstart : m - (j + 1) + 1 = m - j := by omega
      rw [reverseEulerBlock_succ, ih hjm, hdiff,
        choose_two_succ, hstart, finiteQPoch_succ_head]
      have hshift : r ^ (m - j) * r = r ^ (m - j + 1) := by
        rw [pow_succ]
      rw [hshift, pow_add, pow_succ]
      ring

/-- A reciprocal fixed parameter reverses to the finite tail that appears
in the parity-specific Bailey kernel. -/
private theorem qScaledPoch_reverse
    (q : ℂ) (hq : q ≠ 0) (L j : ℕ) (hj : j ≤ L) :
    let r : ℂ := q ^ 2
    r ^ (L * j) *
        Upstream.finiteQPoch (q / r ^ L) r j =
      (-1 : ℂ) ^ j * q ^ j * r ^ Nat.choose j 2 *
        Upstream.finiteQPoch (q * r ^ (L - j)) r j := by
  dsimp
  induction j generalizing L with
  | zero => simp
  | succ j ih =>
      have hjL : j ≤ L := by omega
      have hih := ih L hjL
      let r : ℂ := q ^ 2
      have hr : r ≠ 0 := pow_ne_zero 2 hq
      have hrL : r ^ L ≠ 0 := pow_ne_zero L hr
      have hsub : L - (j + 1) = L - j - 1 := by omega
      have hhead :
          Upstream.finiteQPoch
              (q * r ^ (L - (j + 1))) r (j + 1) =
            (1 - q * r ^ (L - j - 1)) *
              Upstream.finiteQPoch (q * r ^ (L - j)) r j := by
        rw [hsub, finiteQPoch_succ_head]
        congr 2
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      have hstep :
          r ^ L * (1 - (q / r ^ L) * r ^ j) =
            -q * r ^ j * (1 - q * r ^ (L - j - 1)) := by
        have hL : L = j + 1 + (L - j - 1) := by omega
        have hcancel : r ^ L * (q / r ^ L) = q := by
          field_simp [hrL]
        have hrLsplit :
            r ^ L = r ^ (j + 1) * r ^ (L - j - 1) := by
          rw [← pow_add]
          congr 1
        calc
          r ^ L * (1 - (q / r ^ L) * r ^ j) =
              r ^ L - (r ^ L * (q / r ^ L)) * r ^ j := by ring
          _ = r ^ L - q * r ^ j := by rw [hcancel]
          _ = -q * r ^ j * (1 - q * r ^ (L - j - 1)) := by
            rw [hrLsplit, pow_succ]
            dsimp [r]
            ring
      rw [show L * (j + 1) = L * j + L by ring, pow_add,
        Upstream.finiteQPoch_succ]
      calc
        r ^ (L * j) * r ^ L *
              (Upstream.finiteQPoch (q / r ^ L) r j *
                (1 - q / r ^ L * r ^ j)) =
            (r ^ (L * j) *
                Upstream.finiteQPoch (q / r ^ L) r j) *
              (r ^ L * (1 - q / r ^ L * r ^ j)) := by ring
        _ = ((-1 : ℂ) ^ j * q ^ j * r ^ Nat.choose j 2 *
              Upstream.finiteQPoch (q * r ^ (L - j)) r j) *
              (-q * r ^ j *
                (1 - q * r ^ (L - j - 1))) := by rw [hih, hstep]
        _ = (-1 : ℂ) ^ (j + 1) * q ^ (j + 1) *
              r ^ Nat.choose (j + 1) 2 *
              Upstream.finiteQPoch
                (q * r ^ (L - (j + 1))) r (j + 1) := by
          rw [choose_two_succ, hhead, pow_add, pow_succ]
          ring

private theorem fixedBProductTail_homogeneous_aux
    (a q : ℂ) (hq : q ≠ 0) (L j n : ℕ) :
    let r : ℂ := q ^ 2
    let A : ℂ := a * q
    let B : ℂ := q / r ^ L
    r ^ (L * n) *
        (∏ k ∈ Finset.range n, (B - A * r ^ (j + k + 1))) =
      q ^ n *
        Upstream.finiteQPoch (a * r ^ (L + j + 1)) r n := by
  dsimp
  induction n with
  | zero => simp
  | succ n ih =>
      have hr : (q ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 hq
      have hrL : (q ^ 2 : ℂ) ^ L ≠ 0 := pow_ne_zero L hr
      have hcancel :
          (q ^ 2) ^ L * (q / (q ^ 2) ^ L) = q := by
        field_simp [hrL]
      have hfactor :
          (q ^ 2) ^ L *
              (q / (q ^ 2) ^ L -
                (a * q) * (q ^ 2) ^ (j + n + 1)) =
            q *
              (1 - (a * (q ^ 2) ^ (L + j + 1)) *
                (q ^ 2) ^ n) := by
        calc
          (q ^ 2) ^ L *
                (q / (q ^ 2) ^ L -
                  (a * q) * (q ^ 2) ^ (j + n + 1)) =
              (q ^ 2) ^ L * (q / (q ^ 2) ^ L) -
                (q ^ 2) ^ L *
                  ((a * q) * (q ^ 2) ^ (j + n + 1)) := by ring
          _ = q - (q ^ 2) ^ L *
                ((a * q) * (q ^ 2) ^ (j + n + 1)) := by rw [hcancel]
          _ =
              q - a * q * (q ^ 2) ^ (L + j + n + 1) := by
            rw [show (q ^ 2) ^ L *
                ((a * q) * (q ^ 2) ^ (j + n + 1)) =
              a * q * (q ^ 2) ^ (L + j + n + 1) by
                rw [show L + j + n + 1 = L + (j + n + 1) by omega,
                  pow_add]
                ring]
          _ = q *
                (1 - (a * (q ^ 2) ^ (L + j + 1)) *
                  (q ^ 2) ^ n) := by
            rw [show L + j + n + 1 = (L + j + 1) + n by omega,
              pow_add]
            ring
      rw [Finset.prod_range_succ,
        show L * (n + 1) = L * n + L by ring,
        pow_add, Upstream.finiteQPoch_succ, pow_succ]
      calc
        (q ^ 2) ^ (L * n) * (q ^ 2) ^ L *
              ((∏ k ∈ Finset.range n,
                  (q / (q ^ 2) ^ L -
                    a * q * (q ^ 2) ^ (j + k + 1))) *
                (q / (q ^ 2) ^ L -
                  a * q * (q ^ 2) ^ (j + n + 1))) =
            ((q ^ 2) ^ (L * n) *
              (∏ k ∈ Finset.range n,
                (q / (q ^ 2) ^ L -
                  a * q * (q ^ 2) ^ (j + k + 1)))) *
              ((q ^ 2) ^ L *
                (q / (q ^ 2) ^ L -
                  a * q * (q ^ 2) ^ (j + n + 1))) := by ring
        _ = (q ^ n *
              Upstream.finiteQPoch
                (a * (q ^ 2) ^ (L + j + 1)) (q ^ 2) n) *
              (q * (1 -
                a * (q ^ 2) ^ (L + j + 1) * (q ^ 2) ^ n)) := by
          rw [ih, hfactor]
        _ = q ^ n * q *
              (Upstream.finiteQPoch
                (a * (q ^ 2) ^ (L + j + 1)) (q ^ 2) n *
                (1 - a * (q ^ 2) ^ (L + j + 1) *
                  (q ^ 2) ^ n)) := by ring

private theorem fixedBProductTail_homogeneous
    (a q : ℂ) (hq : q ≠ 0) (L m j : ℕ) :
    let r : ℂ := q ^ 2
    let A : ℂ := a * q
    let B : ℂ := q / r ^ L
    let n : ℕ := m - j
    r ^ (L * n) * fixedBProductTail A B r m j =
      q ^ n *
        Upstream.finiteQPoch (a * r ^ (L + j + 1)) r n := by
  dsimp
  simpa [fixedBProductTail] using
    fixedBProductTail_homogeneous_aux a q hq L j (m - j)

@[simp] private theorem fixedBClearedCarry_zero
    (A B r : ℂ) (m : ℕ) :
    fixedBClearedCarry A B r m 0 = 0 := rfl

private theorem sum_range_succ_sub (G : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (G (j + 1) - G j)) =
      G (m + 1) - G 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private def fixedBCertP {R : Type*} [CommRing R]
    (A B r z x : R) : R :=
  r * z * (x - 1) * (A * x - B) * (1 - A * r * z * x)

private def fixedBCertD {R : Type*} [CommRing R]
    (A r z x : R) : R :=
  x * (r * z - 1) * (1 - A * x ^ 2)

private def fixedBRatioN {R : Type*} [CommRing R]
    (A B r z x : R) : R :=
  -A * r * x * (1 - B * x) * (r * z - x) *
    (1 - A * r ^ 2 * x ^ 2) * (1 - A * x)

private def fixedBRatioD {R : Type*} [CommRing R]
    (A B r z x : R) : R :=
  (B - A * r * x) * (1 - A * x ^ 2) *
    (1 - r * x) * (1 - A * r ^ 2 * z * x)

private def fixedBResidualD {R : Type*} [CommRing R]
    (r z x : R) : R :=
  x * (r * z - 1)

private def fixedBResidualN {R : Type*} [CommRing R]
    (A B r z x : R) : R :=
  (B - A * r * z) * fixedBResidualD r z x -
    B * (r * z - x) * (1 - A * r * z * x)

/-- Scalar polynomial identity underlying the fixed-parameter Gosper carry. -/
private theorem fixedB_scalar_certificate
    {R : Type*} [CommRing R] (A B r z x : R) :
    fixedBCertP A B r z (r * x) *
        fixedBRatioN A B r z x *
        fixedBCertD A r z x *
        fixedBResidualD r z x =
      (fixedBCertP A B r z x *
            fixedBCertD A r z (r * x) *
            fixedBResidualD r z x +
        fixedBResidualN A B r z x *
            fixedBCertD A r z (r * x) *
            fixedBCertD A r z x) *
        fixedBRatioD A B r z x := by
  unfold fixedBCertP fixedBCertD fixedBRatioN fixedBRatioD
    fixedBResidualN fixedBResidualD
  set_option maxRecDepth 10000 in
    set_option maxHeartbeats 800000 in
      ring

/-! ## Unconditional polynomial fixed-parameter telescope -/

/-- Ratio numerator after removing the factors already present in the
polynomial continuation and finite-product normalization. -/
private def fixedBRatioNPrimitive {R : Type*} [CommRing R]
    (A B r z x : R) : R :=
  -A * r * x * (1 - B * x) * (r * z - x) * (1 - A * x)

/-- Ratio denominator after removing the continuation factor
`1 - A*x^2`. -/
private def fixedBRatioDPrimitive {R : Type*} [CommRing R]
    (A B r z x : R) : R :=
  (B - A * r * x) * (1 - r * x) * (1 - A * r ^ 2 * z * x)

/-- The next carry certificate with the common leading `r` removed before
evaluation. -/
private def fixedBNextCertPPrimitive {R : Type*} [CommRing R]
    (A B r z x : R) : R :=
  z * (r * x - 1) * (A * r * x - B) * (1 - A * r ^ 2 * z * x)

/-- The next primitive certificate is literally `z` times the primitive
ratio denominator. This is a polynomial identity, not a cancellation. -/
private theorem fixedBNextCertPPrimitive_eq
    {R : Type*} [CommRing R] (A B r z x : R) :
    fixedBNextCertPPrimitive A B r z x =
      z * fixedBRatioDPrimitive A B r z x := by
  unfold fixedBNextCertPPrimitive fixedBRatioDPrimitive
  ring

/-- The fully reduced scalar identity used by the unconditional carry proof.
No factor is divided out at a point. -/
private theorem fixedB_scalar_certificate_core
    {R : Type*} [CommRing R] (A B r z x : R) :
    fixedBCertP A B r z x +
        fixedBResidualN A B r z x * (1 - A * x ^ 2) =
      z * fixedBRatioNPrimitive A B r z x := by
  unfold fixedBCertP fixedBResidualN fixedBResidualD
    fixedBRatioNPrimitive
  ring

/-- Primitive form of the same Gosper certificate. The finite proof below
uses the still smaller `fixedB_scalar_certificate_core`. -/
private theorem fixedB_scalar_certificate_primitive
    {R : Type*} [CommRing R] (A B r z x : R) :
    fixedBNextCertPPrimitive A B r z x *
        fixedBRatioNPrimitive A B r z x =
      (fixedBCertP A B r z x +
          fixedBResidualN A B r z x * (1 - A * x ^ 2)) *
        fixedBRatioDPrimitive A B r z x := by
  rw [fixedBNextCertPPrimitive_eq,
    fixedB_scalar_certificate_core]
  ring

private theorem pow_two_mul_nat (r : ℂ) (j : ℕ) :
    r ^ (2 * j) = (r ^ j) ^ 2 := by
  rw [show 2 * j = j * 2 by omega, pow_mul]

/-- Raising the outer exponent shifts every noninitial reverse-Euler factor
by one power of `r`. -/
private theorem reverseEulerBlock_outer_shift
    (r : ℂ) (m j : ℕ) :
    reverseEulerBlock r (m + 1) (j + 1) =
      r ^ j * (r ^ (m + 1) - 1) *
        reverseEulerBlock r m j := by
  induction j with
  | zero =>
      simp [reverseEulerBlock]
  | succ j ih =>
      rw [reverseEulerBlock_succ r (m + 1) (j + 1),
        reverseEulerBlock_succ r m j, ih]
      have hm : r ^ (m + 1) = r * r ^ m := by
        rw [pow_succ']
      have hj : r ^ (j + 1) = r * r ^ j := by
        rw [pow_succ']
      rw [hm, hj]
      ring

/-- Index prefix for the positive-index polynomial normalization. -/
private noncomputable def fixedBPrimitivePrefix
    (A B r : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) *
    r ^ Nat.choose (k + 1) 2 *
    A ^ (k + 1) *
    Upstream.finiteQPoch (A * r) r k *
    Upstream.finiteQPoch B r (k + 1)

/-- Common polynomial kernel for the positive local transition `j=k+1`. -/
private noncomputable def fixedBPrimitiveKernel
    (A B r : ℂ) (m k : ℕ) : ℂ :=
  fixedBPrimitivePrefix A B r k *
    r ^ k *
    reverseEulerBlock r m k *
    fixedBProductTail A B r m (k + 1) *
    Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) *
    Upstream.finiteQPoch (A * r ^ (m + k + 3)) r (m - k)

/-- Common polynomial kernel for the `j=0` transition. -/
private noncomputable def fixedBBottomKernel
    (A B r : ℂ) (m : ℕ) : ℂ :=
  fixedBProductTail A B r m 0 *
    Upstream.finiteQPoch r r (m + 1) *
    Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1)

private theorem fixedBPrimitivePrefix_succ
    (A B r : ℂ) (k : ℕ) :
    fixedBPrimitivePrefix A B r (k + 1) =
      fixedBPrimitivePrefix A B r k *
        (-A * r ^ (k + 1) *
          (1 - B * r ^ (k + 1)) *
          (1 - A * r ^ (k + 1))) := by
  have hchoose := choose_two_succ (k + 1)
  have hchoosePow :
      r ^ (Nat.choose (k + 1) 2 + (k + 1)) =
        r ^ Nat.choose (k + 1) 2 * r ^ (k + 1) := by
    rw [pow_add]
  have hApoch := Upstream.finiteQPoch_succ (A * r) r k
  have hBpoch := Upstream.finiteQPoch_succ B r (k + 1)
  have hsign :
      (-1 : ℂ) ^ ((k + 1) + 1) =
        (-1 : ℂ) ^ (k + 1) * (-1) := by
    rw [pow_succ]
  have hApow :
      A ^ ((k + 1) + 1) = A ^ (k + 1) * A := by
    rw [pow_succ]
  have hAr : A * r * r ^ k = A * r ^ (k + 1) := by
    rw [pow_succ']
    ring
  unfold fixedBPrimitivePrefix
  rw [hchoose, hchoosePow, hApoch, hBpoch, hsign, hApow, hAr]
  ring

private theorem fixedBClearedCarry_succ_eq_primitivePrefix
    (A B r : ℂ) (m k : ℕ) :
    fixedBClearedCarry A B r m (k + 1) =
      fixedBPrimitivePrefix A B r k *
        r ^ (m + k + 1) *
        reverseEulerBlock r m k *
        fixedBProductTail A B r m k *
        Upstream.finiteQPoch (r ^ (k + 1)) r (m + 1 - k) *
        Upstream.finiteQPoch (A * r ^ (m + k + 2)) r (m + 1 - k) := by
  simp only [fixedBClearedCarry]
  unfold fixedBPrimitivePrefix
  ring

private theorem fixedBClearedTerm_succ_eq_primitivePrefix
    (A B r : ℂ) (m k : ℕ) :
    fixedBClearedTerm A B r m (k + 1) =
      fixedBPrimitivePrefix A B r k *
        r ^ (k + 1) *
        (1 - A * r ^ (2 * (k + 1))) *
        reverseEulerBlock r m (k + 1) *
        fixedBProductTail A B r m (k + 1) *
        Upstream.finiteQPoch (r ^ (k + 2)) r (m - (k + 1)) *
        Upstream.finiteQPoch (A * r ^ (m + k + 2)) r (m - (k + 1)) := by
  simp only [fixedBClearedTerm,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  unfold fixedBPrimitivePrefix
  rw [show (k + 1) + 1 = k + 2 by omega,
    show m + (k + 1) + 1 = m + k + 2 by omega]
  ring

private theorem fixedBClearedTerm_index_zero
    (A B r : ℂ) (m : ℕ) :
    fixedBClearedTerm A B r m 0 =
      fixedBProductTail A B r m 0 *
        Upstream.finiteQPoch r r m *
        Upstream.finiteQPoch (A * r ^ (m + 1)) r m := by
  simp [fixedBClearedTerm, reverseEulerBlock,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]

private theorem fixedBClearedCarry_one
    (A B r : ℂ) (m : ℕ) :
    fixedBClearedCarry A B r m 1 =
      fixedBBottomKernel A B r m *
        (-A * r ^ (m + 1) * (1 - B)) := by
  simp [fixedBClearedCarry, fixedBBottomKernel,
    reverseEulerBlock]
  ring

/-- Current positive-index carry normalized against the primitive scalar
certificate. -/
private theorem fixedBClearedCarry_current_primitive
    (A B r : ℂ) (m k : ℕ) (hk : k < m) :
    fixedBClearedCarry A B r m (k + 1) =
      fixedBPrimitiveKernel A B r m k *
        fixedBCertP A B r (r ^ m) (r ^ (k + 1)) := by
  have htail := fixedBProductTail_head A B r m k hk
  have hq :
      Upstream.finiteQPoch (r ^ (k + 1)) r (m + 1 - k) =
        (1 - r ^ (k + 1)) *
          Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) := by
    rw [show m + 1 - k = (m - k) + 1 by omega,
      finiteQPoch_succ_head]
    congr 2
  have hA :
      Upstream.finiteQPoch
          (A * r ^ (m + k + 2)) r (m + 1 - k) =
        (1 - A * r ^ (m + k + 2)) *
          Upstream.finiteQPoch
            (A * r ^ (m + k + 3)) r (m - k) := by
    rw [show m + 1 - k = (m - k) + 1 by omega,
      finiteQPoch_succ_head]
    congr 2
    rw [show A * r ^ (m + k + 2) * r =
        A * r ^ (m + k + 3) by
      rw [pow_succ]
      ring]
  have hk1 : r ^ (k + 1) = r ^ k * r := by
    rw [pow_succ]
  have hpow :
      r ^ (m + k + 1) = r ^ k * r * r ^ m := by
    rw [show m + k + 1 = (k + 1) + m by omega,
      pow_add, hk1]
  have hm1 : r ^ (m + 1) = r * r ^ m := by
    rw [pow_succ']
  have hAexp :
      r ^ (m + k + 2) = r * r ^ m * r ^ (k + 1) := by
    rw [show m + k + 2 = (m + 1) + (k + 1) by omega,
      pow_add, hm1]
  rw [fixedBClearedCarry_succ_eq_primitivePrefix,
    htail, hq, hA, hpow, hAexp]
  unfold fixedBPrimitiveKernel fixedBCertP
  ring

/-- Next positive-index carry normalized against `z*RatioNPrimitive`. -/
private theorem fixedBClearedCarry_next_primitive
    (A B r : ℂ) (m k : ℕ) (hk : k < m) :
    fixedBClearedCarry A B r m (k + 2) =
      fixedBPrimitiveKernel A B r m k *
        (r ^ m *
          fixedBRatioNPrimitive A B r (r ^ m) (r ^ (k + 1))) := by
  have hpref := fixedBPrimitivePrefix_succ A B r k
  have hreb := reverseEulerBlock_succ r m k
  have hx : r ^ (k + 1) = r ^ k * r := by
    rw [pow_succ]
  have hk2 : r ^ ((k + 1) + 1) = r ^ (k + 1) * r := by
    rw [pow_succ]
  have hpow :
      r ^ (m + k + 2) = r ^ (k + 1) * r * r ^ m := by
    rw [show m + k + 2 = ((k + 1) + 1) + m by omega,
      pow_add, hk2]
  rw [show k + 2 = (k + 1) + 1 by omega,
    fixedBClearedCarry_succ_eq_primitivePrefix A B r m (k + 1)]
  rw [hpref, hreb,
    show m + (k + 1) + 1 = m + k + 2 by omega,
    show (k + 1) + 1 = k + 2 by omega,
    show m + 1 - (k + 1) = m - k by omega,
    show m + (k + 1) + 2 = m + k + 3 by omega,
    hpow]
  unfold fixedBPrimitiveKernel fixedBRatioNPrimitive
  rw [hx]
  ring

/-- The positive-index outer residual has the same primitive kernel. -/
private theorem fixedBClearedResidual_primitive
    (A B r : ℂ) (m k : ℕ) (hk : k < m) :
    fixedBClearedTerm A B r (m + 1) (k + 1) -
        fixedBStepFactor A B r m *
          fixedBClearedTerm A B r m (k + 1) =
      fixedBPrimitiveKernel A B r m k *
        (fixedBResidualN A B r (r ^ m) (r ^ (k + 1)) *
          (1 - A * (r ^ (k + 1)) ^ 2)) := by
  have hq :
      Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) =
        Upstream.finiteQPoch (r ^ (k + 2)) r (m - (k + 1)) *
          (1 - r ^ (m + 1)) := by
    have h := finiteQPoch_movingTail_outer_succ
      (1 : ℂ) r m (k + 1) (by omega)
    simpa [show (k + 1) + 1 = k + 2 by omega,
      show m + 1 - (k + 1) = m - k by omega] using h
  have hA :
      (1 - A * r ^ (m + k + 2)) *
          Upstream.finiteQPoch
            (A * r ^ (m + k + 3)) r (m - k) =
        Upstream.finiteQPoch
            (A * r ^ (m + k + 2)) r (m - (k + 1)) *
          (1 - A * r ^ (2 * m + 1)) *
          (1 - A * r ^ (2 * m + 2)) := by
    have h := finiteQPoch_movingATail_outer_succ
      A r m (k + 1) (by omega)
    simpa [show m + (k + 1) + 1 = m + k + 2 by omega,
      show m + (k + 1) + 2 = m + k + 3 by omega,
      show m + 1 - (k + 1) = m - k by omega] using h
  have hreverse :
      r ^ (k + 1) * (r ^ m - r ^ k) =
        r ^ k * (r ^ (m + 1) - r ^ (k + 1)) := by
    have hm : r ^ (m + 1) = r ^ m * r := by
      rw [pow_succ]
    have hk1 : r ^ (k + 1) = r ^ k * r := by
      rw [pow_succ]
    rw [hm, hk1]
    ring
  have hnew :
      fixedBClearedTerm A B r (m + 1) (k + 1) =
        fixedBPrimitiveKernel A B r m k *
          ((B - A * r ^ (m + 1)) *
            r ^ (k + 1) * (r ^ (m + 1) - 1) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
    rw [fixedBClearedTerm_succ_eq_primitivePrefix]
    rw [show (m + 1) - (k + 1) = m - k by omega,
      show (m + 1) + k + 2 = m + k + 3 by omega,
      reverseEulerBlock_outer_shift r m k,
      fixedBProductTail_outer_succ A B r m (k + 1) (by omega),
      pow_two_mul_nat r (k + 1)]
    unfold fixedBPrimitiveKernel
    ring
  have hold :
      fixedBStepFactor A B r m *
          fixedBClearedTerm A B r m (k + 1) =
        fixedBPrimitiveKernel A B r m k *
          (B * (r ^ (m + 1) - r ^ (k + 1)) *
            (1 - A * r ^ (m + k + 2)) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
    rw [fixedBClearedTerm_succ_eq_primitivePrefix,
      reverseEulerBlock_succ r m k,
      pow_two_mul_nat r (k + 1)]
    unfold fixedBStepFactor fixedBPrimitiveKernel
    calc
      _ = fixedBPrimitivePrefix A B r k *
          (r ^ (k + 1) * (r ^ m - r ^ k)) *
          reverseEulerBlock r m k *
          fixedBProductTail A B r m (k + 1) *
          (Upstream.finiteQPoch (r ^ (k + 2)) r (m - (k + 1)) *
            (1 - r ^ (m + 1))) *
          (Upstream.finiteQPoch
              (A * r ^ (m + k + 2)) r (m - (k + 1)) *
            (1 - A * r ^ (2 * m + 1)) *
            (1 - A * r ^ (2 * m + 2))) *
          B * (1 - A * (r ^ (k + 1)) ^ 2) := by
            ring
      _ = fixedBPrimitivePrefix A B r k *
          (r ^ k * (r ^ (m + 1) - r ^ (k + 1))) *
          reverseEulerBlock r m k *
          fixedBProductTail A B r m (k + 1) *
          Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) *
          ((1 - A * r ^ (m + k + 2)) *
            Upstream.finiteQPoch
              (A * r ^ (m + k + 3)) r (m - k)) *
          B * (1 - A * (r ^ (k + 1)) ^ 2) := by
            rw [hreverse, ← hq, ← hA]
      _ = fixedBPrimitivePrefix A B r k * r ^ k *
          reverseEulerBlock r m k *
          fixedBProductTail A B r m (k + 1) *
          Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) *
          Upstream.finiteQPoch
            (A * r ^ (m + k + 3)) r (m - k) *
          (B * (r ^ (m + 1) - r ^ (k + 1)) *
            (1 - A * r ^ (m + k + 2)) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
            ring
  have hrm : r * r ^ m = r ^ (m + 1) := by
    rw [pow_succ']
  have hArm : A * r * r ^ m = A * r ^ (m + 1) := by
    calc
      A * r * r ^ m = A * (r * r ^ m) := by ring
      _ = A * r ^ (m + 1) := by rw [hrm]
  have hArmx :
      A * r * r ^ m * r ^ (k + 1) =
        A * r ^ (m + k + 2) := by
    calc
      A * r * r ^ m * r ^ (k + 1) =
          A * (r * r ^ m) * r ^ (k + 1) := by ring
      _ = A * r ^ (m + 1) * r ^ (k + 1) := by rw [hrm]
      _ = A * r ^ (m + k + 2) := by
        rw [show m + k + 2 = (m + 1) + (k + 1) by omega,
          pow_add]
        ring
  have hresScalar :
      (B - A * r ^ (m + 1)) *
            r ^ (k + 1) * (r ^ (m + 1) - 1) -
          B * (r ^ (m + 1) - r ^ (k + 1)) *
            (1 - A * r ^ (m + k + 2)) =
        fixedBResidualN A B r (r ^ m) (r ^ (k + 1)) := by
    unfold fixedBResidualN fixedBResidualD
    rw [hArmx, hArm, hrm]
    ring
  calc
    fixedBClearedTerm A B r (m + 1) (k + 1) -
          fixedBStepFactor A B r m *
            fixedBClearedTerm A B r m (k + 1) =
        fixedBPrimitiveKernel A B r m k *
          (((B - A * r ^ (m + 1)) *
              r ^ (k + 1) * (r ^ (m + 1) - 1) -
            B * (r ^ (m + 1) - r ^ (k + 1)) *
              (1 - A * r ^ (m + k + 2))) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
      rw [hnew, hold]
      ring
    _ = fixedBPrimitiveKernel A B r m k *
        (fixedBResidualN A B r (r ^ m) (r ^ (k + 1)) *
          (1 - A * (r ^ (k + 1)) ^ 2)) := by
      rw [hresScalar]

/-- Unconditional local carry identity for every positive old summand. -/
private theorem fixedBCleared_local_positive
    (A B r : ℂ) (m k : ℕ) (hk : k < m) :
    fixedBClearedCarry A B r m (k + 2) -
        fixedBClearedCarry A B r m (k + 1) =
      fixedBClearedTerm A B r (m + 1) (k + 1) -
        fixedBStepFactor A B r m *
          fixedBClearedTerm A B r m (k + 1) := by
  have hcur := fixedBClearedCarry_current_primitive A B r m k hk
  have hnext := fixedBClearedCarry_next_primitive A B r m k hk
  have hres := fixedBClearedResidual_primitive A B r m k hk
  have hscalar := fixedB_scalar_certificate_core
    (R := ℂ) A B r (r ^ m) (r ^ (k + 1))
  have hscalar' :
      r ^ m * fixedBRatioNPrimitive A B r (r ^ m) (r ^ (k + 1)) -
          fixedBCertP A B r (r ^ m) (r ^ (k + 1)) =
        fixedBResidualN A B r (r ^ m) (r ^ (k + 1)) *
          (1 - A * (r ^ (k + 1)) ^ 2) := by
    rw [← hscalar]
    ring
  calc
    fixedBClearedCarry A B r m (k + 2) -
          fixedBClearedCarry A B r m (k + 1) =
        fixedBPrimitiveKernel A B r m k *
          (r ^ m *
              fixedBRatioNPrimitive A B r (r ^ m) (r ^ (k + 1)) -
            fixedBCertP A B r (r ^ m) (r ^ (k + 1))) := by
      rw [hnext, hcur]
      ring
    _ = fixedBPrimitiveKernel A B r m k *
        (fixedBResidualN A B r (r ^ m) (r ^ (k + 1)) *
          (1 - A * (r ^ (k + 1)) ^ 2)) := by
      rw [hscalar']
    _ = fixedBClearedTerm A B r (m + 1) (k + 1) -
        fixedBStepFactor A B r m *
          fixedBClearedTerm A B r m (k + 1) := hres.symm

/-- The base local transition `j=0` is polynomial directly; no continuation
factor is cancelled. -/
private theorem fixedBCleared_local_bottom
    (A B r : ℂ) (m : ℕ) :
    fixedBClearedCarry A B r m 1 -
        fixedBClearedCarry A B r m 0 =
      fixedBClearedTerm A B r (m + 1) 0 -
        fixedBStepFactor A B r m * fixedBClearedTerm A B r m 0 := by
  have hq :
      Upstream.finiteQPoch r r (m + 1) =
        Upstream.finiteQPoch r r m * (1 - r ^ (m + 1)) := by
    simpa using
      (finiteQPoch_movingTail_outer_succ
        (1 : ℂ) r m 0 (by omega))
  have hA :
      (1 - A * r ^ (m + 1)) *
          Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1) =
        Upstream.finiteQPoch (A * r ^ (m + 1)) r m *
          (1 - A * r ^ (2 * m + 1)) *
          (1 - A * r ^ (2 * m + 2)) := by
    simpa using
      (finiteQPoch_movingATail_outer_succ A r m 0 (by omega))
  have hnew :
      fixedBClearedTerm A B r (m + 1) 0 =
        fixedBBottomKernel A B r m *
          (B - A * r ^ (m + 1)) := by
    rw [fixedBClearedTerm_index_zero,
      fixedBProductTail_outer_succ A B r m 0 (by omega),
      show (m + 1) + 1 = m + 2 by omega]
    unfold fixedBBottomKernel
    ring
  have hold :
      fixedBStepFactor A B r m * fixedBClearedTerm A B r m 0 =
        fixedBBottomKernel A B r m *
          (B * (1 - A * r ^ (m + 1))) := by
    rw [fixedBClearedTerm_index_zero]
    unfold fixedBStepFactor fixedBBottomKernel
    calc
      _ = fixedBProductTail A B r m 0 *
          (Upstream.finiteQPoch r r m * (1 - r ^ (m + 1))) *
          (Upstream.finiteQPoch (A * r ^ (m + 1)) r m *
            (1 - A * r ^ (2 * m + 1)) *
            (1 - A * r ^ (2 * m + 2))) * B := by
            ring
      _ = fixedBProductTail A B r m 0 *
          Upstream.finiteQPoch r r (m + 1) *
          ((1 - A * r ^ (m + 1)) *
            Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1)) * B := by
            rw [← hq, ← hA]
      _ = fixedBProductTail A B r m 0 *
          Upstream.finiteQPoch r r (m + 1) *
          Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1) *
          (B * (1 - A * r ^ (m + 1))) := by
            ring
  rw [fixedBClearedCarry_zero, fixedBClearedCarry_one, hnew, hold]
  ring

/-- Unconditional local carry identity. The only hypothesis is the exact
finite summation range `j ≤ m`. -/
private theorem fixedBCleared_local
    (A B r : ℂ) (m j : ℕ) (hj : j ≤ m) :
    fixedBClearedCarry A B r m (j + 1) -
        fixedBClearedCarry A B r m j =
      fixedBClearedTerm A B r (m + 1) j -
        fixedBStepFactor A B r m * fixedBClearedTerm A B r m j := by
  cases j with
  | zero =>
      simpa using fixedBCleared_local_bottom A B r m
  | succ k =>
      have hk : k < m := by omega
      simpa [show k + 1 + 1 = k + 2 by omega] using
        fixedBCleared_local_positive A B r m k hk

/-- The terminal carry is the negative of the new top summand. No parameter
is assumed nonzero. -/
private theorem fixedBClearedCarry_top
    (A B r : ℂ) (m : ℕ) :
    fixedBClearedCarry A B r m (m + 1) =
      -fixedBClearedTerm A B r (m + 1) (m + 1) := by
  have hcarry :
      fixedBClearedCarry A B r m (m + 1) =
        (-1 : ℂ) ^ (m + 1) *
          r ^ Nat.choose (m + 1) 2 *
          A ^ (m + 1) * r ^ (m + m + 1) *
          Upstream.finiteQPoch (A * r) r m *
          Upstream.finiteQPoch B r (m + 1) *
          reverseEulerBlock r m m *
          (1 - r ^ (m + 1)) *
          (1 - A * r ^ (m + m + 2)) := by
    simp [fixedBClearedCarry, fixedBProductTail]
  have hterm :
      fixedBClearedTerm A B r (m + 1) (m + 1) =
        (1 - A * r ^ (2 * (m + 1))) *
          Upstream.finiteQPoch (A * r) r m *
          Upstream.finiteQPoch B r (m + 1) *
          (-1 : ℂ) ^ (m + 1) *
          r ^ Nat.choose (m + 1) 2 *
          A ^ (m + 1) * r ^ (m + 1) *
          reverseEulerBlock r (m + 1) (m + 1) := by
    simp [fixedBClearedTerm, fixedBProductTail,
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  have hAexp : m + m + 2 = 2 * (m + 1) := by omega
  have hrpow :
      r ^ (m + m + 1) = r ^ (m + 1) * r ^ m := by
    rw [show m + m + 1 = (m + 1) + m by omega, pow_add]
  rw [hcarry, hterm, hAexp, hrpow,
    reverseEulerBlock_outer_shift r m m]
  ring

/-- Telescoping the unconditional local carry identity gives the cleared
fixed-parameter recurrence for every complex `A`, `B`, and `r`. -/
private theorem fixedBClearedSum_recurrence
    (A B r : ℂ) (m : ℕ) :
    fixedBClearedSum A B r (m + 1) =
      fixedBStepFactor A B r m * fixedBClearedSum A B r m := by
  have htel :
      (∑ j ∈ Finset.range (m + 1),
        (fixedBClearedTerm A B r (m + 1) j -
          fixedBStepFactor A B r m * fixedBClearedTerm A B r m j)) =
        fixedBClearedCarry A B r m (m + 1) := by
    calc
      (∑ j ∈ Finset.range (m + 1),
          (fixedBClearedTerm A B r (m + 1) j -
            fixedBStepFactor A B r m * fixedBClearedTerm A B r m j)) =
        ∑ j ∈ Finset.range (m + 1),
          (fixedBClearedCarry A B r m (j + 1) -
            fixedBClearedCarry A B r m j) := by
          apply Finset.sum_congr rfl
          intro j hjmem
          have hjle : j ≤ m := by
            have hjlt := Finset.mem_range.mp hjmem
            omega
          exact (fixedBCleared_local A B r m j hjle).symm
      _ = fixedBClearedCarry A B r m (m + 1) -
          fixedBClearedCarry A B r m 0 :=
        sum_range_succ_sub (fun j => fixedBClearedCarry A B r m j) m
      _ = fixedBClearedCarry A B r m (m + 1) := by simp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at htel
  have htop := fixedBClearedCarry_top A B r m
  rw [htop] at htel
  unfold fixedBClearedSum
  rw [Finset.sum_range_succ]
  linear_combination htel

/-! ## Closure of the fixed-parameter telescope -/

/-- Any sequence satisfying the cleared first-order telescope has the expected
finite-product closed form. This is polynomial: no factor is divided out. -/
private theorem fixedBClearedSum_closed_of_recurrence
    (A B r : ℂ)
    (hrec : ∀ m : ℕ,
      fixedBClearedSum A B r (m + 1) =
        fixedBStepFactor A B r m * fixedBClearedSum A B r m) :
    ∀ m : ℕ,
      fixedBClearedSum A B r m =
        B ^ m * Upstream.finiteQPoch r r m *
          Upstream.finiteQPoch (A * r) r (2 * m) := by
  intro m
  induction m with
  | zero =>
      simp [fixedBClearedSum, fixedBClearedTerm, reverseEulerBlock,
        fixedBProductTail,
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  | succ m ih =>
      rw [hrec m, ih]
      have hr : r * r ^ m = r ^ (m + 1) := by
        rw [pow_succ']
      have hEuler :
          Upstream.finiteQPoch r r (m + 1) =
            Upstream.finiteQPoch r r m * (1 - r ^ (m + 1)) := by
        rw [Upstream.finiteQPoch_succ, hr]
      have hA1 :
          (A * r) * r ^ (2 * m) = A * r ^ (2 * m + 1) := by
        rw [pow_succ']
        ring
      have hA2 :
          (A * r) * r ^ (2 * m + 1) = A * r ^ (2 * m + 2) := by
        rw [pow_succ']
        ring
      have hA :
          Upstream.finiteQPoch (A * r) r (2 * (m + 1)) =
            Upstream.finiteQPoch (A * r) r (2 * m) *
              (1 - A * r ^ (2 * m + 1)) *
              (1 - A * r ^ (2 * m + 2)) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega,
          finiteQPoch_add_two, hA1, hA2]
      rw [hEuler, hA, pow_succ]
      unfold fixedBStepFactor
      ring

private theorem fixedBClearedSum_closed
    (A B r : ℂ) (m : ℕ) :
    fixedBClearedSum A B r m =
      B ^ m * Upstream.finiteQPoch r r m *
        Upstream.finiteQPoch (A * r) r (2 * m) := by
  exact fixedBClearedSum_closed_of_recurrence A B r
    (fun k => fixedBClearedSum_recurrence A B r k) m

/-- Product-expanded public form of the one-parameter terminating
`{}_6\phi_5` telescope.  The private carry proof above is the mathematical
content; this wrapper exposes only its polynomial conclusion so later
source specializations do not depend on private implementation names. -/
theorem fixedBClearedSum_closed_expanded
    (A B r : ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation A r j *
        Upstream.finiteQPoch B r j *
        (-1 : ℂ) ^ j * r ^ Nat.choose j 2 *
        A ^ j * r ^ j *
        (∏ k ∈ Finset.range j, (r ^ m - r ^ k)) *
        (∏ k ∈ Finset.range (m - j),
          (B - A * r ^ (j + k + 1))) *
        Upstream.finiteQPoch (r ^ (j + 1)) r (m - j) *
        Upstream.finiteQPoch
          (A * r ^ (m + j + 1)) r (m - j)) =
      B ^ m * Upstream.finiteQPoch r r m *
        Upstream.finiteQPoch (A * r) r (2 * m) := by
  simpa [fixedBClearedSum, fixedBClearedTerm,
    reverseEulerBlock, fixedBProductTail] using
      fixedBClearedSum_closed A B r m

/-! ## Terminating 6phi5 sister master -/

/-- The two moving denominator blocks are kept polynomially. -/
private noncomputable def sixProductTail
    (A B C r : ℂ) (m j : ℕ) : ℂ :=
  fixedBProductTail A B r m j *
    fixedBProductTail A C r m j

private theorem sixProductTail_outer_succ
    (A B C r : ℂ) (m j : ℕ) (hj : j ≤ m) :
    sixProductTail A B C r (m + 1) j =
      sixProductTail A B C r m j *
        (B - A * r ^ (m + 1)) *
        (C - A * r ^ (m + 1)) := by
  unfold sixProductTail
  rw [fixedBProductTail_outer_succ A B r m j hj,
    fixedBProductTail_outer_succ A C r m j hj]
  ring

private theorem sixProductTail_head
    (A B C r : ℂ) (m j : ℕ) (hj : j < m) :
    sixProductTail A B C r m j =
      (B - A * r ^ (j + 1)) *
        (C - A * r ^ (j + 1)) *
        sixProductTail A B C r m (j + 1) := by
  unfold sixProductTail
  rw [fixedBProductTail_head A B r m j hj,
    fixedBProductTail_head A C r m j hj]
  ring

@[simp] private theorem sixProductTail_diag
    (A B C r : ℂ) (m : ℕ) :
    sixProductTail A B C r m m = 1 := by
  simp [sixProductTail, fixedBProductTail]

/-- Completely denominator-free terminating 6phi5 summand. -/
noncomputable def sixClearedTerm
    (A B C r : ℂ) (m j : ℕ) : ℂ :=
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation A r j *
    Upstream.finiteQPoch B r j *
    Upstream.finiteQPoch C r j *
    A ^ j * r ^ j *
    reverseEulerBlock r m j *
    sixProductTail A B C r m j *
    Upstream.finiteQPoch (r ^ (j + 1)) r (m - j) *
    Upstream.finiteQPoch (A * r ^ (m + j + 1)) r (m - j)

noncomputable def sixClearedSum
    (A B C r : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), sixClearedTerm A B C r m j

private def sixStepFactor
    (A B C r : ℂ) (m : ℕ) : ℂ :=
  (B * C - A * r ^ (m + 1)) *
    (1 - r ^ (m + 1)) *
    (1 - A * r ^ (2 * m + 1)) *
    (1 - A * r ^ (2 * m + 2))

/-- Polynomial telescope carry for the full terminating 6phi5 sum. -/
private noncomputable def sixCarry
    (A B C r : ℂ) (m : ℕ) : ℕ → ℂ
  | 0 => 0
  | j + 1 =>
      A ^ (j + 1) * r ^ (m + j + 1) *
        Upstream.finiteQPoch (A * r) r j *
        Upstream.finiteQPoch B r (j + 1) *
        Upstream.finiteQPoch C r (j + 1) *
        reverseEulerBlock r m j *
        sixProductTail A B C r m j *
        Upstream.finiteQPoch (r ^ (j + 1)) r (m + 1 - j) *
        Upstream.finiteQPoch
          (A * r ^ (m + j + 2)) r (m + 1 - j)

@[simp] private theorem sixCarry_zero
    (A B C r : ℂ) (m : ℕ) :
    sixCarry A B C r m 0 = 0 := rfl

/-- Positive-index front shared by the carry and summand residual. -/
private noncomputable def sixPrimitivePrefix
    (A B C r : ℂ) (k : ℕ) : ℂ :=
  A ^ (k + 1) *
    Upstream.finiteQPoch (A * r) r k *
    Upstream.finiteQPoch B r (k + 1) *
    Upstream.finiteQPoch C r (k + 1)

/-- Common polynomial kernel for the positive local transition `j = k+1`. -/
private noncomputable def sixPrimitiveKernel
    (A B C r : ℂ) (m k : ℕ) : ℂ :=
  sixPrimitivePrefix A B C r k *
    r ^ k *
    reverseEulerBlock r m k *
    sixProductTail A B C r m (k + 1) *
    Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) *
    Upstream.finiteQPoch (A * r ^ (m + k + 3)) r (m - k)

/-- Common polynomial kernel for the bottom local transition. -/
private noncomputable def sixBottomKernel
    (A B C r : ℂ) (m : ℕ) : ℂ :=
  sixProductTail A B C r m 0 *
    Upstream.finiteQPoch r r (m + 1) *
    Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1)

/-- Current-carry scalar after all common finite-product factors are removed. -/
private def sixCertP {R : Type*} [CommRing R]
    (A B C r z x : R) : R :=
  r * z * (1 - x) *
    (B - A * x) * (C - A * x) *
    (1 - A * r * z * x)

/-- Next-carry scalar after the same common kernel is removed. -/
private def sixNextN {R : Type*} [CommRing R]
    (A B C r z x : R) : R :=
  A * r * z *
    (1 - A * x) * (1 - B * x) * (1 - C * x) *
    (r * z - x)

/-- Outer-step residual after removal of the continuation factor
`1 - A*x^2`. -/
private def sixResidualN {R : Type*} [CommRing R]
    (A B C r z x : R) : R :=
  x * (r * z - 1) *
      (B - A * r * z) * (C - A * r * z) -
    (r * z - x) * (B * C - A * r * z) *
      (1 - A * r * z * x)

/-- Fully polynomial scalar certificate. No specialization or cancellation
is used anywhere in this identity. -/
private theorem six_scalar_certificate
    {R : Type*} [CommRing R] (A B C r z x : R) :
    sixNextN A B C r z x - sixCertP A B C r z x =
      (1 - A * x ^ 2) * sixResidualN A B C r z x := by
  unfold sixNextN sixCertP sixResidualN
  ring

private theorem sixPrimitivePrefix_succ
    (A B C r : ℂ) (k : ℕ) :
    sixPrimitivePrefix A B C r (k + 1) =
      sixPrimitivePrefix A B C r k *
        (A * (1 - A * r ^ (k + 1)) *
          (1 - B * r ^ (k + 1)) *
          (1 - C * r ^ (k + 1))) := by
  have hApoch := Upstream.finiteQPoch_succ (A * r) r k
  have hBpoch := Upstream.finiteQPoch_succ B r (k + 1)
  have hCpoch := Upstream.finiteQPoch_succ C r (k + 1)
  have hApow :
      A ^ ((k + 1) + 1) = A ^ (k + 1) * A := by
    rw [pow_succ]
  have hAr : A * r * r ^ k = A * r ^ (k + 1) := by
    rw [pow_succ']
    ring
  unfold sixPrimitivePrefix
  rw [hApow, hApoch, hBpoch, hCpoch, hAr]
  ring

private theorem sixCarry_succ_eq_primitivePrefix
    (A B C r : ℂ) (m k : ℕ) :
    sixCarry A B C r m (k + 1) =
      sixPrimitivePrefix A B C r k *
        r ^ (m + k + 1) *
        reverseEulerBlock r m k *
        sixProductTail A B C r m k *
        Upstream.finiteQPoch (r ^ (k + 1)) r (m + 1 - k) *
        Upstream.finiteQPoch
          (A * r ^ (m + k + 2)) r (m + 1 - k) := by
  simp only [sixCarry]
  unfold sixPrimitivePrefix
  ring

private theorem sixClearedTerm_succ_eq_primitivePrefix
    (A B C r : ℂ) (m k : ℕ) :
    sixClearedTerm A B C r m (k + 1) =
      sixPrimitivePrefix A B C r k *
        r ^ (k + 1) *
        (1 - A * r ^ (2 * (k + 1))) *
        reverseEulerBlock r m (k + 1) *
        sixProductTail A B C r m (k + 1) *
        Upstream.finiteQPoch (r ^ (k + 2)) r (m - (k + 1)) *
        Upstream.finiteQPoch
          (A * r ^ (m + k + 2)) r (m - (k + 1)) := by
  simp only [sixClearedTerm,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  unfold sixPrimitivePrefix
  rw [show (k + 1) + 1 = k + 2 by omega,
    show m + (k + 1) + 1 = m + k + 2 by omega]
  ring

private theorem sixClearedTerm_index_zero
    (A B C r : ℂ) (m : ℕ) :
    sixClearedTerm A B C r m 0 =
      sixProductTail A B C r m 0 *
        Upstream.finiteQPoch r r m *
        Upstream.finiteQPoch (A * r ^ (m + 1)) r m := by
  simp [sixClearedTerm, reverseEulerBlock,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]

private theorem sixCarry_one
    (A B C r : ℂ) (m : ℕ) :
    sixCarry A B C r m 1 =
      sixBottomKernel A B C r m *
        (A * r ^ (m + 1) * (1 - B) * (1 - C)) := by
  simp [sixCarry, sixBottomKernel, reverseEulerBlock]
  ring

/-- Current positive carry normalized to `sixCertP`. -/
private theorem sixCarry_current_primitive
    (A B C r : ℂ) (m k : ℕ) (hk : k < m) :
    sixCarry A B C r m (k + 1) =
      sixPrimitiveKernel A B C r m k *
        sixCertP A B C r (r ^ m) (r ^ (k + 1)) := by
  have htail := sixProductTail_head A B C r m k hk
  have hq :
      Upstream.finiteQPoch (r ^ (k + 1)) r (m + 1 - k) =
        (1 - r ^ (k + 1)) *
          Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) := by
    rw [show m + 1 - k = (m - k) + 1 by omega,
      finiteQPoch_succ_head]
    congr 2
  have hA :
      Upstream.finiteQPoch
          (A * r ^ (m + k + 2)) r (m + 1 - k) =
        (1 - A * r ^ (m + k + 2)) *
          Upstream.finiteQPoch
            (A * r ^ (m + k + 3)) r (m - k) := by
    rw [show m + 1 - k = (m - k) + 1 by omega,
      finiteQPoch_succ_head]
    congr 2
    rw [show A * r ^ (m + k + 2) * r =
        A * r ^ (m + k + 3) by
      rw [pow_succ]
      ring]
  have hk1 : r ^ (k + 1) = r ^ k * r := by
    rw [pow_succ]
  have hpow :
      r ^ (m + k + 1) = r ^ k * r * r ^ m := by
    rw [show m + k + 1 = (k + 1) + m by omega,
      pow_add, hk1]
  have hm1 : r ^ (m + 1) = r * r ^ m := by
    rw [pow_succ']
  have hAexp :
      r ^ (m + k + 2) = r * r ^ m * r ^ (k + 1) := by
    rw [show m + k + 2 = (m + 1) + (k + 1) by omega,
      pow_add, hm1]
  rw [sixCarry_succ_eq_primitivePrefix,
    htail, hq, hA, hpow, hAexp]
  unfold sixPrimitiveKernel sixCertP
  ring

/-- Next positive carry normalized to `sixNextN`. -/
private theorem sixCarry_next_primitive
    (A B C r : ℂ) (m k : ℕ) (hk : k < m) :
    sixCarry A B C r m (k + 2) =
      sixPrimitiveKernel A B C r m k *
        sixNextN A B C r (r ^ m) (r ^ (k + 1)) := by
  have hpref := sixPrimitivePrefix_succ A B C r k
  have hreb := reverseEulerBlock_succ r m k
  have hx : r ^ (k + 1) = r ^ k * r := by
    rw [pow_succ]
  have hk2 : r ^ ((k + 1) + 1) = r ^ (k + 1) * r := by
    rw [pow_succ]
  have hpow :
      r ^ (m + k + 2) = r ^ (k + 1) * r * r ^ m := by
    rw [show m + k + 2 = ((k + 1) + 1) + m by omega,
      pow_add, hk2]
  rw [show k + 2 = (k + 1) + 1 by omega,
    sixCarry_succ_eq_primitivePrefix A B C r m (k + 1)]
  rw [hpref, hreb,
    show m + (k + 1) + 1 = m + k + 2 by omega,
    show (k + 1) + 1 = k + 2 by omega,
    show m + 1 - (k + 1) = m - k by omega,
    show m + (k + 1) + 2 = m + k + 3 by omega,
    hpow]
  unfold sixPrimitiveKernel sixNextN
  rw [hx]
  ring

/-- The positive-index outer residual has the same primitive kernel. -/
private theorem sixClearedResidual_primitive
    (A B C r : ℂ) (m k : ℕ) (hk : k < m) :
    sixClearedTerm A B C r (m + 1) (k + 1) -
        sixStepFactor A B C r m *
          sixClearedTerm A B C r m (k + 1) =
      sixPrimitiveKernel A B C r m k *
        ((1 - A * (r ^ (k + 1)) ^ 2) *
          sixResidualN A B C r (r ^ m) (r ^ (k + 1))) := by
  have hq :
      Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) =
        Upstream.finiteQPoch (r ^ (k + 2)) r (m - (k + 1)) *
          (1 - r ^ (m + 1)) := by
    have h := finiteQPoch_movingTail_outer_succ
      (1 : ℂ) r m (k + 1) (by omega)
    simpa [show (k + 1) + 1 = k + 2 by omega,
      show m + 1 - (k + 1) = m - k by omega] using h
  have hA :
      (1 - A * r ^ (m + k + 2)) *
          Upstream.finiteQPoch
            (A * r ^ (m + k + 3)) r (m - k) =
        Upstream.finiteQPoch
            (A * r ^ (m + k + 2)) r (m - (k + 1)) *
          (1 - A * r ^ (2 * m + 1)) *
          (1 - A * r ^ (2 * m + 2)) := by
    have h := finiteQPoch_movingATail_outer_succ
      A r m (k + 1) (by omega)
    simpa [show m + (k + 1) + 1 = m + k + 2 by omega,
      show m + (k + 1) + 2 = m + k + 3 by omega,
      show m + 1 - (k + 1) = m - k by omega] using h
  have hreverse :
      r ^ (k + 1) * (r ^ m - r ^ k) =
        r ^ k * (r ^ (m + 1) - r ^ (k + 1)) := by
    have hm : r ^ (m + 1) = r ^ m * r := by
      rw [pow_succ]
    have hk1 : r ^ (k + 1) = r ^ k * r := by
      rw [pow_succ]
    rw [hm, hk1]
    ring
  have hnew :
      sixClearedTerm A B C r (m + 1) (k + 1) =
        sixPrimitiveKernel A B C r m k *
          (r ^ (k + 1) * (r ^ (m + 1) - 1) *
            (B - A * r ^ (m + 1)) *
            (C - A * r ^ (m + 1)) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
    rw [sixClearedTerm_succ_eq_primitivePrefix]
    rw [show (m + 1) - (k + 1) = m - k by omega,
      show (m + 1) + k + 2 = m + k + 3 by omega,
      reverseEulerBlock_outer_shift r m k,
      sixProductTail_outer_succ A B C r m (k + 1) (by omega),
      pow_two_mul_nat r (k + 1)]
    unfold sixPrimitiveKernel
    ring
  have hold :
      sixStepFactor A B C r m *
          sixClearedTerm A B C r m (k + 1) =
        sixPrimitiveKernel A B C r m k *
          ((r ^ (m + 1) - r ^ (k + 1)) *
            (B * C - A * r ^ (m + 1)) *
            (1 - A * r ^ (m + k + 2)) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
    rw [sixClearedTerm_succ_eq_primitivePrefix,
      reverseEulerBlock_succ r m k,
      pow_two_mul_nat r (k + 1)]
    unfold sixStepFactor sixPrimitiveKernel
    calc
      _ = sixPrimitivePrefix A B C r k *
          (r ^ (k + 1) * (r ^ m - r ^ k)) *
          reverseEulerBlock r m k *
          sixProductTail A B C r m (k + 1) *
          (Upstream.finiteQPoch (r ^ (k + 2)) r (m - (k + 1)) *
            (1 - r ^ (m + 1))) *
          (Upstream.finiteQPoch
              (A * r ^ (m + k + 2)) r (m - (k + 1)) *
            (1 - A * r ^ (2 * m + 1)) *
            (1 - A * r ^ (2 * m + 2))) *
          (B * C - A * r ^ (m + 1)) *
          (1 - A * (r ^ (k + 1)) ^ 2) := by
            ring
      _ = sixPrimitivePrefix A B C r k *
          (r ^ k * (r ^ (m + 1) - r ^ (k + 1))) *
          reverseEulerBlock r m k *
          sixProductTail A B C r m (k + 1) *
          Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) *
          ((1 - A * r ^ (m + k + 2)) *
            Upstream.finiteQPoch
              (A * r ^ (m + k + 3)) r (m - k)) *
          (B * C - A * r ^ (m + 1)) *
          (1 - A * (r ^ (k + 1)) ^ 2) := by
            rw [hreverse, ← hq, ← hA]
      _ = sixPrimitivePrefix A B C r k * r ^ k *
          reverseEulerBlock r m k *
          sixProductTail A B C r m (k + 1) *
          Upstream.finiteQPoch (r ^ (k + 2)) r (m - k) *
          Upstream.finiteQPoch
            (A * r ^ (m + k + 3)) r (m - k) *
          ((r ^ (m + 1) - r ^ (k + 1)) *
            (B * C - A * r ^ (m + 1)) *
            (1 - A * r ^ (m + k + 2)) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
              ring
  have hrm : r * r ^ m = r ^ (m + 1) := by
    rw [pow_succ']
  have hArm : A * r * r ^ m = A * r ^ (m + 1) := by
    calc
      A * r * r ^ m = A * (r * r ^ m) := by ring
      _ = A * r ^ (m + 1) := by rw [hrm]
  have hArmx :
      A * r * r ^ m * r ^ (k + 1) =
        A * r ^ (m + k + 2) := by
    calc
      A * r * r ^ m * r ^ (k + 1) =
          A * (r * r ^ m) * r ^ (k + 1) := by ring
      _ = A * r ^ (m + 1) * r ^ (k + 1) := by rw [hrm]
      _ = A * r ^ (m + k + 2) := by
        rw [show m + k + 2 = (m + 1) + (k + 1) by omega,
          pow_add]
        ring
  have hresScalar :
      r ^ (k + 1) * (r ^ (m + 1) - 1) *
            (B - A * r ^ (m + 1)) *
            (C - A * r ^ (m + 1)) -
          (r ^ (m + 1) - r ^ (k + 1)) *
            (B * C - A * r ^ (m + 1)) *
            (1 - A * r ^ (m + k + 2)) =
        sixResidualN A B C r (r ^ m) (r ^ (k + 1)) := by
    unfold sixResidualN
    rw [hArmx, hArm, hrm]
  calc
    sixClearedTerm A B C r (m + 1) (k + 1) -
          sixStepFactor A B C r m *
            sixClearedTerm A B C r m (k + 1) =
        sixPrimitiveKernel A B C r m k *
          ((r ^ (k + 1) * (r ^ (m + 1) - 1) *
                (B - A * r ^ (m + 1)) *
                (C - A * r ^ (m + 1)) -
              (r ^ (m + 1) - r ^ (k + 1)) *
                (B * C - A * r ^ (m + 1)) *
                (1 - A * r ^ (m + k + 2))) *
            (1 - A * (r ^ (k + 1)) ^ 2)) := by
      rw [hnew, hold]
      ring
    _ = sixPrimitiveKernel A B C r m k *
        ((1 - A * (r ^ (k + 1)) ^ 2) *
          sixResidualN A B C r (r ^ m) (r ^ (k + 1))) := by
      rw [hresScalar]
      ring

/-- Unconditional local carry identity for every positive old summand. -/
private theorem sixCleared_local_positive
    (A B C r : ℂ) (m k : ℕ) (hk : k < m) :
    sixCarry A B C r m (k + 2) -
        sixCarry A B C r m (k + 1) =
      sixClearedTerm A B C r (m + 1) (k + 1) -
        sixStepFactor A B C r m *
          sixClearedTerm A B C r m (k + 1) := by
  have hcur := sixCarry_current_primitive A B C r m k hk
  have hnext := sixCarry_next_primitive A B C r m k hk
  have hres := sixClearedResidual_primitive A B C r m k hk
  have hscalar := six_scalar_certificate
    (R := ℂ) A B C r (r ^ m) (r ^ (k + 1))
  calc
    sixCarry A B C r m (k + 2) -
          sixCarry A B C r m (k + 1) =
        sixPrimitiveKernel A B C r m k *
          (sixNextN A B C r (r ^ m) (r ^ (k + 1)) -
            sixCertP A B C r (r ^ m) (r ^ (k + 1))) := by
      rw [hnext, hcur]
      ring
    _ = sixPrimitiveKernel A B C r m k *
        ((1 - A * (r ^ (k + 1)) ^ 2) *
          sixResidualN A B C r (r ^ m) (r ^ (k + 1))) := by
      rw [hscalar]
    _ = sixClearedTerm A B C r (m + 1) (k + 1) -
        sixStepFactor A B C r m *
          sixClearedTerm A B C r m (k + 1) := hres.symm

/-- Bottom transition `j=0`; no continuation factor is cancelled. -/
private theorem sixCleared_local_bottom
    (A B C r : ℂ) (m : ℕ) :
    sixCarry A B C r m 1 - sixCarry A B C r m 0 =
      sixClearedTerm A B C r (m + 1) 0 -
        sixStepFactor A B C r m * sixClearedTerm A B C r m 0 := by
  have hq :
      Upstream.finiteQPoch r r (m + 1) =
        Upstream.finiteQPoch r r m * (1 - r ^ (m + 1)) := by
    simpa using
      (finiteQPoch_movingTail_outer_succ
        (1 : ℂ) r m 0 (by omega))
  have hA :
      (1 - A * r ^ (m + 1)) *
          Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1) =
        Upstream.finiteQPoch (A * r ^ (m + 1)) r m *
          (1 - A * r ^ (2 * m + 1)) *
          (1 - A * r ^ (2 * m + 2)) := by
    simpa using
      (finiteQPoch_movingATail_outer_succ A r m 0 (by omega))
  have hnew :
      sixClearedTerm A B C r (m + 1) 0 =
        sixBottomKernel A B C r m *
          ((B - A * r ^ (m + 1)) *
            (C - A * r ^ (m + 1))) := by
    rw [sixClearedTerm_index_zero,
      sixProductTail_outer_succ A B C r m 0 (by omega),
      show (m + 1) + 1 = m + 2 by omega]
    unfold sixBottomKernel
    ring
  have hold :
      sixStepFactor A B C r m * sixClearedTerm A B C r m 0 =
        sixBottomKernel A B C r m *
          ((B * C - A * r ^ (m + 1)) *
            (1 - A * r ^ (m + 1))) := by
    rw [sixClearedTerm_index_zero]
    unfold sixStepFactor sixBottomKernel
    calc
      _ = sixProductTail A B C r m 0 *
          (Upstream.finiteQPoch r r m * (1 - r ^ (m + 1))) *
          (Upstream.finiteQPoch (A * r ^ (m + 1)) r m *
            (1 - A * r ^ (2 * m + 1)) *
            (1 - A * r ^ (2 * m + 2))) *
          (B * C - A * r ^ (m + 1)) := by
            ring
      _ = sixProductTail A B C r m 0 *
          Upstream.finiteQPoch r r (m + 1) *
          ((1 - A * r ^ (m + 1)) *
            Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1)) *
          (B * C - A * r ^ (m + 1)) := by
            rw [← hq, ← hA]
      _ = sixProductTail A B C r m 0 *
          Upstream.finiteQPoch r r (m + 1) *
          Upstream.finiteQPoch (A * r ^ (m + 2)) r (m + 1) *
          ((B * C - A * r ^ (m + 1)) *
            (1 - A * r ^ (m + 1))) := by
              ring
  rw [sixCarry_zero, sixCarry_one, hnew, hold]
  ring

/-- Unconditional local carry identity on the exact summation range. -/
private theorem sixCleared_local
    (A B C r : ℂ) (m j : ℕ) (hj : j ≤ m) :
    sixCarry A B C r m (j + 1) - sixCarry A B C r m j =
      sixClearedTerm A B C r (m + 1) j -
        sixStepFactor A B C r m * sixClearedTerm A B C r m j := by
  cases j with
  | zero =>
      simpa using sixCleared_local_bottom A B C r m
  | succ k =>
      have hk : k < m := by omega
      simpa [show k + 1 + 1 = k + 2 by omega] using
        sixCleared_local_positive A B C r m k hk

/-- The terminal carry is exactly the negative of the new top summand. -/
private theorem sixCarry_top
    (A B C r : ℂ) (m : ℕ) :
    sixCarry A B C r m (m + 1) =
      -sixClearedTerm A B C r (m + 1) (m + 1) := by
  have hcarry :
      sixCarry A B C r m (m + 1) =
        A ^ (m + 1) * r ^ (m + m + 1) *
          Upstream.finiteQPoch (A * r) r m *
          Upstream.finiteQPoch B r (m + 1) *
          Upstream.finiteQPoch C r (m + 1) *
          reverseEulerBlock r m m *
          (1 - r ^ (m + 1)) *
          (1 - A * r ^ (m + m + 2)) := by
    simp [sixCarry, sixProductTail, fixedBProductTail]
  have hterm :
      sixClearedTerm A B C r (m + 1) (m + 1) =
        (1 - A * r ^ (2 * (m + 1))) *
          Upstream.finiteQPoch (A * r) r m *
          Upstream.finiteQPoch B r (m + 1) *
          Upstream.finiteQPoch C r (m + 1) *
          A ^ (m + 1) * r ^ (m + 1) *
          reverseEulerBlock r (m + 1) (m + 1) := by
    simp [sixClearedTerm, sixProductTail, fixedBProductTail,
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  have hAexp : m + m + 2 = 2 * (m + 1) := by omega
  have hrpow :
      r ^ (m + m + 1) = r ^ (m + 1) * r ^ m := by
    rw [show m + m + 1 = (m + 1) + m by omega, pow_add]
  rw [hcarry, hterm, hAexp, hrpow,
    reverseEulerBlock_outer_shift r m m]
  ring

/-- Telescoping `sixCleared_local` and cancelling the top carry. -/
private theorem sixClearedSum_recurrence
    (A B C r : ℂ) (m : ℕ) :
    sixClearedSum A B C r (m + 1) =
      sixStepFactor A B C r m * sixClearedSum A B C r m := by
  have htel :
      (∑ j ∈ Finset.range (m + 1),
        (sixClearedTerm A B C r (m + 1) j -
          sixStepFactor A B C r m * sixClearedTerm A B C r m j)) =
        sixCarry A B C r m (m + 1) := by
    calc
      (∑ j ∈ Finset.range (m + 1),
          (sixClearedTerm A B C r (m + 1) j -
            sixStepFactor A B C r m * sixClearedTerm A B C r m j)) =
        ∑ j ∈ Finset.range (m + 1),
          (sixCarry A B C r m (j + 1) - sixCarry A B C r m j) := by
          apply Finset.sum_congr rfl
          intro j hjmem
          have hjle : j ≤ m := by
            have hjlt := Finset.mem_range.mp hjmem
            omega
          exact (sixCleared_local A B C r m j hjle).symm
      _ = sixCarry A B C r m (m + 1) - sixCarry A B C r m 0 :=
        sum_range_succ_sub (fun j => sixCarry A B C r m j) m
      _ = sixCarry A B C r m (m + 1) := by simp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at htel
  have htop := sixCarry_top A B C r m
  rw [htop] at htel
  unfold sixClearedSum
  rw [Finset.sum_range_succ]
  linear_combination htel

/-- Closure of any sequence satisfying the preceding polynomial recurrence. -/
private theorem sixClearedSum_closed_of_recurrence
    (A B C r : ℂ)
    (hrec : ∀ m : ℕ,
      sixClearedSum A B C r (m + 1) =
        sixStepFactor A B C r m * sixClearedSum A B C r m) :
    ∀ m : ℕ,
      sixClearedSum A B C r m =
        fixedBProduct A (B * C) r m *
          Upstream.finiteQPoch r r m *
          Upstream.finiteQPoch (A * r) r (2 * m) := by
  intro m
  induction m with
  | zero =>
      simp [sixClearedSum, sixClearedTerm, sixProductTail,
        fixedBProductTail, reverseEulerBlock, fixedBProduct,
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  | succ m ih =>
      rw [hrec m, ih, fixedBProduct_succ]
      have hr : r * r ^ m = r ^ (m + 1) := by
        rw [pow_succ']
      have hEuler :
          Upstream.finiteQPoch r r (m + 1) =
            Upstream.finiteQPoch r r m * (1 - r ^ (m + 1)) := by
        rw [Upstream.finiteQPoch_succ, hr]
      have hA1 :
          (A * r) * r ^ (2 * m) = A * r ^ (2 * m + 1) := by
        rw [pow_succ']
        ring
      have hA2 :
          (A * r) * r ^ (2 * m + 1) = A * r ^ (2 * m + 2) := by
        rw [pow_succ']
        ring
      have hA :
          Upstream.finiteQPoch (A * r) r (2 * (m + 1)) =
            Upstream.finiteQPoch (A * r) r (2 * m) *
              (1 - A * r ^ (2 * m + 1)) *
              (1 - A * r ^ (2 * m + 2)) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega,
          finiteQPoch_add_two, hA1, hA2]
      rw [hEuler, hA]
      unfold sixStepFactor
      ring

theorem sixClearedSum_closed
    (A B C r : ℂ) (m : ℕ) :
    sixClearedSum A B C r m =
      fixedBProduct A (B * C) r m *
        Upstream.finiteQPoch r r m *
        Upstream.finiteQPoch (A * r) r (2 * m) := by
  exact sixClearedSum_closed_of_recurrence A B C r
    (fun k => sixClearedSum_recurrence A B C r k) m

/-- Product-expanded form used by the finite Entry 4.3.3 specialization. -/
theorem sixClearedTerm_expanded
    (A B C r : ℂ) (m j : ℕ) :
    sixClearedTerm A B C r m j =
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation A r j *
        Upstream.finiteQPoch B r j *
        Upstream.finiteQPoch C r j *
        A ^ j * r ^ j *
        (∏ k ∈ Finset.range j, (r ^ m - r ^ k)) *
        (∏ k ∈ Finset.range (m - j),
          (B - A * r ^ (j + k + 1))) *
        (∏ k ∈ Finset.range (m - j),
          (C - A * r ^ (j + k + 1))) *
        Upstream.finiteQPoch (r ^ (j + 1)) r (m - j) *
        Upstream.finiteQPoch
          (A * r ^ (m + j + 1)) r (m - j) := by
  unfold sixClearedTerm sixProductTail reverseEulerBlock fixedBProductTail
  ring

/-! The first three instances independently check both carry boundaries and
the first interior transition before the general product normalization. -/

private theorem fixedBCleared_local_zero
    (A B r : ℂ) :
    fixedBClearedCarry A B r 0 1 -
        fixedBClearedCarry A B r 0 0 =
      fixedBClearedTerm A B r 1 0 -
        fixedBStepFactor A B r 0 * fixedBClearedTerm A B r 0 0 := by
  norm_num [fixedBClearedCarry, fixedBClearedTerm, fixedBStepFactor,
    reverseEulerBlock, fixedBProductTail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
    Upstream.finiteQPoch, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

private theorem fixedBCleared_local_one_zero
    (A B r : ℂ) :
    fixedBClearedCarry A B r 1 1 -
        fixedBClearedCarry A B r 1 0 =
      fixedBClearedTerm A B r 2 0 -
        fixedBStepFactor A B r 1 * fixedBClearedTerm A B r 1 0 := by
  norm_num [fixedBClearedCarry, fixedBClearedTerm, fixedBStepFactor,
    reverseEulerBlock, fixedBProductTail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
    Upstream.finiteQPoch, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

private theorem fixedBCleared_local_one_one
    (A B r : ℂ) :
    fixedBClearedCarry A B r 1 2 -
        fixedBClearedCarry A B r 1 1 =
      fixedBClearedTerm A B r 2 1 -
        fixedBStepFactor A B r 1 * fixedBClearedTerm A B r 1 1 := by
  norm_num [fixedBClearedCarry, fixedBClearedTerm, fixedBStepFactor,
    reverseEulerBlock, fixedBProductTail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
    Upstream.finiteQPoch, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

@[simp] private theorem fixedBClearedSum_zero (A B r : ℂ) :
    fixedBClearedSum A B r 0 = 1 := by
  simp [fixedBClearedSum, fixedBClearedTerm, reverseEulerBlock,
    fixedBProductTail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]

/-- The first fixed-parameter case checks the carry normalization before the
general telescoping proof. -/
private theorem fixedBClearedSum_one (A B r : ℂ) :
    fixedBClearedSum A B r 1 =
      B * Upstream.finiteQPoch r r 1 *
        Upstream.finiteQPoch (A * r) r 2 := by
  norm_num [fixedBClearedSum, fixedBClearedTerm, reverseEulerBlock,
    fixedBProductTail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
    Upstream.finiteQPoch, Finset.sum_range_succ]
  ring

/-! ## Source-specialization arithmetic -/

/-- The later limiting-Bailey weight at the even index contributes exactly the
missing `2*j^2+j`; this is the arithmetic bridge to `sourceExponent`. -/
private theorem alphaExponent_add_evenTriangular (j : ℕ) :
    3 * j ^ 2 + RNotesQseries.triangular (2 * j) =
      5 * j ^ 2 + j := by
  rw [RNotesQseries.triangular, triangular_two_mul]
  ring

/-- Scaling a reciprocal terminating parameter contributes one global `q^m`.
This is the only place in the nonzero-q specialization where cancellation is
used; the public cleared identity will handle `q = 0` separately. -/
private theorem reciprocalScale_cancel
    (q : ℂ) (hq : q ≠ 0) (L m : ℕ) :
    (q ^ 2) ^ (L * m) * (q / (q ^ 2) ^ L) ^ m = q ^ m := by
  have hpow :
      ((q ^ 2) ^ L) ^ m = (q ^ 2) ^ (L * m) := by
    rw [← pow_mul]
  rw [div_pow, hpow]
  simp only [div_eq_mul_inv]
  have hden : (q ^ 2) ^ (L * m) ≠ 0 :=
    pow_ne_zero (L * m) (pow_ne_zero 2 hq)
  have hcancel :
      (q ^ 2) ^ (L * m) * ((q ^ 2) ^ (L * m))⁻¹ = 1 :=
    mul_inv_cancel₀ hden
  calc
    (q ^ 2) ^ (L * m) *
          (q ^ m * ((q ^ 2) ^ (L * m))⁻¹) =
        q ^ m *
          ((q ^ 2) ^ (L * m) * ((q ^ 2) ^ (L * m))⁻¹) := by
      ring
    _ = q ^ m := by rw [hcancel, mul_one]

/-- The three signs and the three `r^(choose j 2)` powers in the fixed
certificate reduce to the source alpha monomial when `r = q^2` and
`A = a*q`. -/
private theorem fixedBAlphaMonomial
    (a q : ℂ) (j : ℕ) :
    (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
        (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
          ((a * q) ^ j * (q ^ 2) ^ j)) *
        ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) =
      (-1 : ℂ) ^ j * a ^ j * q ^ (3 * j ^ 2) := by
  have hsign :
      (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have hqpow :
      q ^ (2 * Nat.choose j 2) *
          q ^ (2 * Nat.choose j 2) *
          q ^ j * q ^ (2 * j) *
          q ^ (2 * Nat.choose j 2) =
        q ^ (3 * j ^ 2) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    calc
      2 * Nat.choose j 2 + 2 * Nat.choose j 2 + j +
            2 * j + 2 * Nat.choose j 2 =
          6 * Nat.choose j 2 + 3 * j := by ring
      _ = 3 * j ^ 2 := six_choose_two_add_three j
  calc
    (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
          (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
            ((a * q) ^ j * (q ^ 2) ^ j)) *
          ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) =
        (((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j) *
          a ^ j *
          (q ^ (2 * Nat.choose j 2) *
            q ^ (2 * Nat.choose j 2) *
            q ^ j * q ^ (2 * j) *
            q ^ (2 * Nat.choose j 2)) := by
      simp only [mul_pow,
        (pow_mul q 2 (Nat.choose j 2)).symm,
        (pow_mul q 2 j).symm]
      ring
    _ = (-1 : ℂ) ^ j * a ^ j *
          (q ^ (2 * Nat.choose j 2) *
            q ^ (2 * Nat.choose j 2) *
            q ^ j * q ^ (2 * j) *
            q ^ (2 * Nat.choose j 2)) := by
      rw [hsign]
      ring
    _ = (-1 : ℂ) ^ j * a ^ j * q ^ (3 * j ^ 2) := by
      rw [hqpow]

/-! ### Parity interlacing of the base-q tails -/

private theorem baileyQTail_even_split
    (q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    baileyQTail q (2 * M) j =
      Upstream.finiteQPoch (q * (q ^ 2) ^ (M - j)) (q ^ 2) j *
        Upstream.finiteQPoch ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j := by
  have hstart :
      q ^ (2 * M - 2 * j + 1) =
        q * (q ^ 2) ^ (M - j) := by
    calc
      q ^ (2 * M - 2 * j + 1) =
          q ^ (2 * (M - j) + 1) := by
        congr 1
        omega
      _ = q * q ^ (2 * (M - j)) := by rw [pow_succ']
      _ = q * (q ^ 2) ^ (M - j) := by rw [pow_mul]
  have hnext :
      (q * (q ^ 2) ^ (M - j)) * q =
        (q ^ 2) ^ (M - j + 1) := by
    rw [pow_succ']
    ring
  unfold baileyQTail
  rw [finiteQPoch_even_odd, hstart, hnext]

private theorem baileyQTail_odd_split
    (q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    baileyQTail q (2 * M + 1) j =
      Upstream.finiteQPoch (q * (q ^ 2) ^ (M + 1 - j)) (q ^ 2) j *
        Upstream.finiteQPoch ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j := by
  have hstart :
      q ^ (2 * M + 1 - 2 * j + 1) =
        (q ^ 2) ^ (M - j + 1) := by
    calc
      q ^ (2 * M + 1 - 2 * j + 1) =
          q ^ (2 * (M - j + 1)) := by
        congr 1
        omega
      _ = (q ^ 2) ^ (M - j + 1) := by rw [pow_mul]
  have hidx : M - j + 1 = M + 1 - j := by omega
  have hnext :
      (q ^ 2) ^ (M - j + 1) * q =
        q * (q ^ 2) ^ (M + 1 - j) := by
    rw [hidx]
    ring
  unfold baileyQTail
  rw [finiteQPoch_even_odd, hstart, hnext]
  ring

private theorem baileyATail_even_split
    (a q : ℂ) (M j : ℕ) :
    baileyATail a q (2 * M) M j =
      Upstream.finiteQPoch
          (a * (q ^ 2) ^ (M + j + 1)) (q ^ 2) (M - j) *
        Upstream.finiteQPoch
          ((a * q) * (q ^ 2) ^ (M + j + 1)) (q ^ 2) (M - j) := by
  have hstart :
      (a * q ^ 2) * q ^ (2 * M + 2 * j) =
        a * (q ^ 2) ^ (M + j + 1) := by
    calc
      (a * q ^ 2) * q ^ (2 * M + 2 * j) =
          a * (q ^ 2 * q ^ (2 * M + 2 * j)) := by ring
      _ = a * q ^ (2 + (2 * M + 2 * j)) := by rw [← pow_add]
      _ = a * q ^ (2 * (M + j + 1)) := by
        congr 2
        ring
      _ = a * (q ^ 2) ^ (M + j + 1) := by rw [pow_mul]
  have hnext :
      (a * (q ^ 2) ^ (M + j + 1)) * q =
        (a * q) * (q ^ 2) ^ (M + j + 1) := by
    ring
  unfold baileyATail
  rw [finiteQPoch_even_odd, hstart, hnext]

private theorem baileyATail_odd_split
    (a q : ℂ) (M j : ℕ) :
    baileyATail a q (2 * M + 1) M j =
      Upstream.finiteQPoch
          (a * (q ^ 2) ^ (M + j + 2)) (q ^ 2) (M - j) *
        Upstream.finiteQPoch
          ((a * q) * (q ^ 2) ^ (M + j + 1)) (q ^ 2) (M - j) := by
  have hstart :
      (a * q ^ 2) * q ^ (2 * M + 1 + 2 * j) =
        (a * q) * (q ^ 2) ^ (M + j + 1) := by
    calc
      (a * q ^ 2) * q ^ (2 * M + 1 + 2 * j) =
          a * (q ^ 2 * q ^ (2 * M + 1 + 2 * j)) := by ring
      _ = a * q ^ (2 + (2 * M + 1 + 2 * j)) := by rw [← pow_add]
      _ = a * q ^ (1 + 2 * (M + j + 1)) := by
        congr 2
        ring
      _ = a * (q * q ^ (2 * (M + j + 1))) := by
        rw [pow_add]
        simp
      _ = (a * q) * (q ^ 2) ^ (M + j + 1) := by
        rw [pow_mul]
        ring
  have hnext :
      ((a * q) * (q ^ 2) ^ (M + j + 1)) * q =
        a * (q ^ 2) ^ (M + j + 2) := by
    rw [pow_succ']
    ring
  unfold baileyATail
  rw [finiteQPoch_even_odd, hstart, hnext]
  ring

/-! ### Fixed summand fronts under the reciprocal specialization -/

private theorem fixedBClearedFront_even
    (a q : ℂ) (hq : q ≠ 0) (M j : ℕ) (hj : j ≤ M) :
    (q ^ 2) ^ (M * j) *
        (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          Upstream.finiteQPoch (q / (q ^ 2) ^ M) (q ^ 2) j *
          (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
          (a * q) ^ j * (q ^ 2) ^ j *
          reverseEulerBlock (q ^ 2) M j) =
      q ^ j * entry431EvenAlphaNumerator a q j *
        baileyQTail q (2 * M) j := by
  have hB := qScaledPoch_reverse q hq M j hj
  dsimp at hB
  have hR := reverseEulerBlock_eq_tail (q ^ 2) M j hj
  have hmono := fixedBAlphaMonomial a q j
  have hQ := baileyQTail_even_split q M j hj
  rw [hQ]
  unfold entry431EvenAlphaNumerator
  calc
    (q ^ 2) ^ (M * j) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            Upstream.finiteQPoch (q / (q ^ 2) ^ M) (q ^ 2) j *
            (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (a * q) ^ j * (q ^ 2) ^ j *
            reverseEulerBlock (q ^ 2) M j) =
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          ((q ^ 2) ^ (M * j) *
            Upstream.finiteQPoch (q / (q ^ 2) ^ M) (q ^ 2) j) *
          (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
            ((a * q) ^ j * (q ^ 2) ^ j)) *
          reverseEulerBlock (q ^ 2) M j := by ring
    _ = RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          (((-1 : ℂ) ^ j * q ^ j *
              (q ^ 2) ^ Nat.choose j 2) *
            Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M - j)) (q ^ 2) j) *
          (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
            ((a * q) ^ j * (q ^ 2) ^ j)) *
          (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by
      rw [hB, hR]
    _ = q ^ j *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
              ((a * q) ^ j * (q ^ 2) ^ j)) *
            ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2)) *
          (Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M - j)) (q ^ 2) j *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by ring
    _ = q ^ j *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          ((-1 : ℂ) ^ j * a ^ j * q ^ (3 * j ^ 2)) *
          (Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M - j)) (q ^ 2) j *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by
      rw [hmono]
    _ = q ^ j *
          ((-1 : ℂ) ^ j *
            RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            a ^ j * q ^ (3 * j ^ 2)) *
          (Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M - j)) (q ^ 2) j *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by ring

private theorem fixedBClearedFront_odd
    (a q : ℂ) (hq : q ≠ 0) (M j : ℕ) (hj : j ≤ M) :
    (q ^ 2) ^ ((M + 1) * j) *
        (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          Upstream.finiteQPoch (q / (q ^ 2) ^ (M + 1)) (q ^ 2) j *
          (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
          (a * q) ^ j * (q ^ 2) ^ j *
          reverseEulerBlock (q ^ 2) M j) =
      q ^ j * entry431EvenAlphaNumerator a q j *
        baileyQTail q (2 * M + 1) j := by
  have hjL : j ≤ M + 1 := by omega
  have hB := qScaledPoch_reverse q hq (M + 1) j hjL
  dsimp at hB
  have hR := reverseEulerBlock_eq_tail (q ^ 2) M j hj
  have hmono := fixedBAlphaMonomial a q j
  have hQ := baileyQTail_odd_split q M j hj
  rw [hQ]
  unfold entry431EvenAlphaNumerator
  calc
    (q ^ 2) ^ ((M + 1) * j) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            Upstream.finiteQPoch
              (q / (q ^ 2) ^ (M + 1)) (q ^ 2) j *
            (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (a * q) ^ j * (q ^ 2) ^ j *
            reverseEulerBlock (q ^ 2) M j) =
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          ((q ^ 2) ^ ((M + 1) * j) *
            Upstream.finiteQPoch
              (q / (q ^ 2) ^ (M + 1)) (q ^ 2) j) *
          (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
            ((a * q) ^ j * (q ^ 2) ^ j)) *
          reverseEulerBlock (q ^ 2) M j := by ring
    _ = RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          (((-1 : ℂ) ^ j * q ^ j *
              (q ^ 2) ^ Nat.choose j 2) *
            Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M + 1 - j)) (q ^ 2) j) *
          (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
            ((a * q) ^ j * (q ^ 2) ^ j)) *
          (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by
      rw [hB, hR]
    _ = q ^ j *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) *
              ((a * q) ^ j * (q ^ 2) ^ j)) *
            ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2)) *
          (Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M + 1 - j)) (q ^ 2) j *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by ring
    _ = q ^ j *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) j *
          ((-1 : ℂ) ^ j * a ^ j * q ^ (3 * j ^ 2)) *
          (Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M + 1 - j)) (q ^ 2) j *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by
      rw [hmono]
    _ = q ^ j *
          ((-1 : ℂ) ^ j *
            RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            a ^ j * q ^ (3 * j ^ 2)) *
          (Upstream.finiteQPoch
              (q * (q ^ 2) ^ (M + 1 - j)) (q ^ 2) j *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) := by ring

/-! ### Fixed summand tails under the reciprocal specialization -/

private theorem fixedBClearedTail_even
    (a q : ℂ) (hq : q ≠ 0) (M j : ℕ) :
    (q ^ 2) ^ (M * (M - j)) *
        fixedBProductTail
          (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j *
        Upstream.finiteQPoch
          ((a * q) * (q ^ 2) ^ (M + j + 1))
          (q ^ 2) (M - j) =
      q ^ (M - j) * baileyATail a q (2 * M) M j := by
  have hB := fixedBProductTail_homogeneous a q hq M M j
  dsimp at hB
  have hA := baileyATail_even_split a q M j
  calc
    (q ^ 2) ^ (M * (M - j)) *
          fixedBProductTail
            (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j *
          Upstream.finiteQPoch
            ((a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) =
        ((q ^ 2) ^ (M * (M - j)) *
          fixedBProductTail
            (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j) *
          Upstream.finiteQPoch
            ((a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) := by ring
    _ = (q ^ (M - j) *
          Upstream.finiteQPoch
            (a * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j)) *
          Upstream.finiteQPoch
            ((a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) := by rw [hB]
    _ = q ^ (M - j) * baileyATail a q (2 * M) M j := by
      rw [hA]
      ring

private theorem fixedBClearedTail_odd
    (a q : ℂ) (hq : q ≠ 0) (M j : ℕ) :
    (q ^ 2) ^ ((M + 1) * (M - j)) *
        fixedBProductTail
          (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j *
        Upstream.finiteQPoch
          ((a * q) * (q ^ 2) ^ (M + j + 1))
          (q ^ 2) (M - j) =
      q ^ (M - j) * baileyATail a q (2 * M + 1) M j := by
  have hB := fixedBProductTail_homogeneous a q hq (M + 1) M j
  dsimp at hB
  have hidx : M + 1 + j + 1 = M + j + 2 := by omega
  rw [hidx] at hB
  have hA := baileyATail_odd_split a q M j
  calc
    (q ^ 2) ^ ((M + 1) * (M - j)) *
          fixedBProductTail
            (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j *
          Upstream.finiteQPoch
            ((a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) =
        ((q ^ 2) ^ ((M + 1) * (M - j)) *
          fixedBProductTail
            (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j) *
          Upstream.finiteQPoch
            ((a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) := by ring
    _ = (q ^ (M - j) *
          Upstream.finiteQPoch
            (a * (q ^ 2) ^ (M + j + 2))
            (q ^ 2) (M - j)) *
          Upstream.finiteQPoch
            ((a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) := by rw [hB]
    _ = q ^ (M - j) * baileyATail a q (2 * M + 1) M j := by
      rw [hA]
      ring

/-! ### Fixed summand to cleared Bailey summand -/

private theorem fixedBClearedTerm_specialize_even_scaled
    (a q : ℂ) (hq : q ≠ 0) (M j : ℕ) (hj : j ≤ M) :
    (q ^ 2) ^ (M * M) *
        fixedBClearedTerm
          (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j =
      q ^ M * clearedBaileyTerm a q (2 * M) M j := by
  have hfront := fixedBClearedFront_even a q hq M j hj
  have htail := fixedBClearedTail_even a q hq M j
  have hsum : j + (M - j) = M := Nat.add_sub_of_le hj
  have hscale : M * M = M * j + M * (M - j) := by
    calc
      M * M = M * (j + (M - j)) := by rw [hsum]
      _ = M * j + M * (M - j) := by ring
  have hqscale : q ^ j * q ^ (M - j) = q ^ M := by
    rw [← pow_add, hsum]
  unfold fixedBClearedTerm clearedBaileyTerm alphaEulerTail
  rw [hscale, pow_add]
  calc
    ((q ^ 2) ^ (M * j) * (q ^ 2) ^ (M * (M - j))) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            Upstream.finiteQPoch (q / (q ^ 2) ^ M) (q ^ 2) j *
            (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (a * q) ^ j * (q ^ 2) ^ j *
            reverseEulerBlock (q ^ 2) M j *
            fixedBProductTail
              (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j *
            Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
              (q ^ 2) (M - j) *
            Upstream.finiteQPoch
              ((a * q) * (q ^ 2) ^ (M + j + 1))
              (q ^ 2) (M - j)) =
        ((q ^ 2) ^ (M * j) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            Upstream.finiteQPoch (q / (q ^ 2) ^ M) (q ^ 2) j *
            (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (a * q) ^ j * (q ^ 2) ^ j *
            reverseEulerBlock (q ^ 2) M j)) *
          ((q ^ 2) ^ (M * (M - j)) *
            fixedBProductTail
              (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j *
            Upstream.finiteQPoch
              ((a * q) * (q ^ 2) ^ (M + j + 1))
              (q ^ 2) (M - j)) *
          Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
            (q ^ 2) (M - j) := by ring
    _ = (q ^ j * entry431EvenAlphaNumerator a q j *
          baileyQTail q (2 * M) j) *
        (q ^ (M - j) * baileyATail a q (2 * M) M j) *
        Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
          (q ^ 2) (M - j) := by
      rw [hfront, htail]
    _ = q ^ M *
        (entry431EvenAlphaNumerator a q j *
          Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
            (q ^ 2) (M - j) *
          baileyQTail q (2 * M) j *
          baileyATail a q (2 * M) M j) := by
      rw [← hqscale]
      ring

private theorem fixedBClearedTerm_specialize_odd_scaled
    (a q : ℂ) (hq : q ≠ 0) (M j : ℕ) (hj : j ≤ M) :
    (q ^ 2) ^ ((M + 1) * M) *
        fixedBClearedTerm
          (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j =
      q ^ M * clearedBaileyTerm a q (2 * M + 1) M j := by
  have hfront := fixedBClearedFront_odd a q hq M j hj
  have htail := fixedBClearedTail_odd a q hq M j
  have hsum : j + (M - j) = M := Nat.add_sub_of_le hj
  have hscale :
      (M + 1) * M =
        (M + 1) * j + (M + 1) * (M - j) := by
    calc
      (M + 1) * M = (M + 1) * (j + (M - j)) := by rw [hsum]
      _ = (M + 1) * j + (M + 1) * (M - j) := by ring
  have hqscale : q ^ j * q ^ (M - j) = q ^ M := by
    rw [← pow_add, hsum]
  unfold fixedBClearedTerm clearedBaileyTerm alphaEulerTail
  rw [hscale, pow_add]
  calc
    ((q ^ 2) ^ ((M + 1) * j) *
        (q ^ 2) ^ ((M + 1) * (M - j))) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            Upstream.finiteQPoch
              (q / (q ^ 2) ^ (M + 1)) (q ^ 2) j *
            (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (a * q) ^ j * (q ^ 2) ^ j *
            reverseEulerBlock (q ^ 2) M j *
            fixedBProductTail
              (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j *
            Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
              (q ^ 2) (M - j) *
            Upstream.finiteQPoch
              ((a * q) * (q ^ 2) ^ (M + j + 1))
              (q ^ 2) (M - j)) =
        ((q ^ 2) ^ ((M + 1) * j) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) j *
            Upstream.finiteQPoch
              (q / (q ^ 2) ^ (M + 1)) (q ^ 2) j *
            (-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            (a * q) ^ j * (q ^ 2) ^ j *
            reverseEulerBlock (q ^ 2) M j)) *
          ((q ^ 2) ^ ((M + 1) * (M - j)) *
            fixedBProductTail
              (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j *
            Upstream.finiteQPoch
              ((a * q) * (q ^ 2) ^ (M + j + 1))
              (q ^ 2) (M - j)) *
          Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
            (q ^ 2) (M - j) := by ring
    _ = (q ^ j * entry431EvenAlphaNumerator a q j *
          baileyQTail q (2 * M + 1) j) *
        (q ^ (M - j) * baileyATail a q (2 * M + 1) M j) *
        Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
          (q ^ 2) (M - j) := by
      rw [hfront, htail]
    _ = q ^ M *
        (entry431EvenAlphaNumerator a q j *
          Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
            (q ^ 2) (M - j) *
          baileyQTail q (2 * M + 1) j *
          baileyATail a q (2 * M + 1) M j) := by
      rw [← hqscale]
      ring

private theorem fixedBClearedSum_specialize_even_scaled
    (a q : ℂ) (hq : q ≠ 0) (M : ℕ) :
    (q ^ 2) ^ (M * M) *
        fixedBClearedSum
          (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M =
      q ^ M * clearedBaileySum a q (2 * M) M := by
  unfold fixedBClearedSum clearedBaileySum
  calc
    (q ^ 2) ^ (M * M) *
          (∑ j ∈ Finset.range (M + 1),
            fixedBClearedTerm
              (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j) =
        ∑ j ∈ Finset.range (M + 1),
          (q ^ 2) ^ (M * M) *
            fixedBClearedTerm
              (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M j := by
      rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (M + 1),
          q ^ M * clearedBaileyTerm a q (2 * M) M j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjM : j ≤ M := by
        have := Finset.mem_range.mp hj
        omega
      exact fixedBClearedTerm_specialize_even_scaled a q hq M j hjM
    _ = q ^ M *
          (∑ j ∈ Finset.range (M + 1),
            clearedBaileyTerm a q (2 * M) M j) := by
      rw [Finset.mul_sum]

private theorem fixedBClearedSum_specialize_odd_scaled
    (a q : ℂ) (hq : q ≠ 0) (M : ℕ) :
    (q ^ 2) ^ ((M + 1) * M) *
        fixedBClearedSum
          (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M =
      q ^ M * clearedBaileySum a q (2 * M + 1) M := by
  unfold fixedBClearedSum clearedBaileySum
  calc
    (q ^ 2) ^ ((M + 1) * M) *
          (∑ j ∈ Finset.range (M + 1),
            fixedBClearedTerm
              (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j) =
        ∑ j ∈ Finset.range (M + 1),
          (q ^ 2) ^ ((M + 1) * M) *
            fixedBClearedTerm
              (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M j := by
      rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (M + 1),
          q ^ M * clearedBaileyTerm a q (2 * M + 1) M j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjM : j ≤ M := by
        have := Finset.mem_range.mp hj
        omega
      exact fixedBClearedTerm_specialize_odd_scaled a q hq M j hjM
    _ = q ^ M *
          (∑ j ∈ Finset.range (M + 1),
            clearedBaileyTerm a q (2 * M + 1) M j) := by
      rw [Finset.mul_sum]

/-! ### Public denominator-cleared Bailey identities -/

private theorem clearedBailey_even_of_ne_zero
    (a q : ℂ) (hq : q ≠ 0) (M : ℕ) :
    clearedBaileySum a q (2 * M) M =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
  have hbridge := fixedBClearedSum_specialize_even_scaled a q hq M
  have hclosed := fixedBClearedSum_closed
    (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M
  have hscale := reciprocalScale_cancel q hq M M
  have hAarg : (a * q) * (q ^ 2) = a * q ^ 3 := by
    rw [pow_succ]
    ring
  have hfixed :
      (q ^ 2) ^ (M * M) *
          fixedBClearedSum
            (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M =
        q ^ M *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
    rw [hclosed, hAarg]
    calc
      (q ^ 2) ^ (M * M) *
            ((q / (q ^ 2) ^ M) ^ M *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) =
          ((q ^ 2) ^ (M * M) *
              (q / (q ^ 2) ^ M) ^ M) *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
        ring
      _ = q ^ M *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
        rw [hscale]
  have hc :
      q ^ M * clearedBaileySum a q (2 * M) M =
        q ^ M *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
    calc
      q ^ M * clearedBaileySum a q (2 * M) M =
          (q ^ 2) ^ (M * M) *
            fixedBClearedSum
              (a * q) (q / (q ^ 2) ^ M) (q ^ 2) M := hbridge.symm
      _ = _ := hfixed
  have hqm : q ^ M ≠ 0 := pow_ne_zero M hq
  have hcancel : q ^ M * (q ^ M)⁻¹ = 1 := mul_inv_cancel₀ hqm
  calc
    clearedBaileySum a q (2 * M) M =
        (q ^ M * (q ^ M)⁻¹) *
          clearedBaileySum a q (2 * M) M := by rw [hcancel, one_mul]
    _ = (q ^ M)⁻¹ *
          (q ^ M * clearedBaileySum a q (2 * M) M) := by ring
    _ = (q ^ M)⁻¹ *
          (q ^ M *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M))) := by
      rw [hc]
    _ = (q ^ M * (q ^ M)⁻¹) *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by ring
    _ = _ := by rw [hcancel, one_mul]

private theorem clearedBailey_odd_of_ne_zero
    (a q : ℂ) (hq : q ≠ 0) (M : ℕ) :
    clearedBaileySum a q (2 * M + 1) M =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
  have hbridge := fixedBClearedSum_specialize_odd_scaled a q hq M
  have hclosed := fixedBClearedSum_closed
    (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M
  have hscale := reciprocalScale_cancel q hq (M + 1) M
  have hAarg : (a * q) * (q ^ 2) = a * q ^ 3 := by
    rw [pow_succ]
    ring
  have hfixed :
      (q ^ 2) ^ ((M + 1) * M) *
          fixedBClearedSum
            (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M =
        q ^ M *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
    rw [hclosed, hAarg]
    calc
      (q ^ 2) ^ ((M + 1) * M) *
            ((q / (q ^ 2) ^ (M + 1)) ^ M *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) =
          ((q ^ 2) ^ ((M + 1) * M) *
              (q / (q ^ 2) ^ (M + 1)) ^ M) *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
        ring
      _ = q ^ M *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
        rw [hscale]
  have hc :
      q ^ M * clearedBaileySum a q (2 * M + 1) M =
        q ^ M *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by
    calc
      q ^ M * clearedBaileySum a q (2 * M + 1) M =
          (q ^ 2) ^ ((M + 1) * M) *
            fixedBClearedSum
              (a * q) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M := hbridge.symm
      _ = _ := hfixed
  have hqm : q ^ M ≠ 0 := pow_ne_zero M hq
  have hcancel : q ^ M * (q ^ M)⁻¹ = 1 := mul_inv_cancel₀ hqm
  calc
    clearedBaileySum a q (2 * M + 1) M =
        (q ^ M * (q ^ M)⁻¹) *
          clearedBaileySum a q (2 * M + 1) M := by rw [hcancel, one_mul]
    _ = (q ^ M)⁻¹ *
          (q ^ M * clearedBaileySum a q (2 * M + 1) M) := by ring
    _ = (q ^ M)⁻¹ *
          (q ^ M *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
              Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M))) := by
      rw [hc]
    _ = (q ^ M * (q ^ M)⁻¹) *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- A finite q-Pochhammer with zero parameter is identically one. -/
private theorem finiteQPoch_zero_parameter_entry431
    (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch 0 q n = 1 := by
  rw [finiteQPoch_eq_prod_range]
  simp

private theorem qPochhammer_zero_base_entry431 (n : ℕ) :
    RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [RNotesQseries.qPochhammer_succ, ih]
      norm_num

/-- At `q=0`, the zero-index cleared Bailey summand is exactly one. -/
private theorem clearedBaileyTerm_q_zero_zero
    (a : ℂ) (N M : ℕ) :
    clearedBaileyTerm a 0 N M 0 = 1 := by
  simp [clearedBaileyTerm, entry431EvenAlphaNumerator,
    alphaEulerTail, baileyQTail, baileyATail,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  rw [qPochhammer_zero_base_entry431,
    qPochhammer_zero_base_entry431]
  norm_num

/-- At `q=0`, every positive-index summand vanishes because its explicit
alpha monomial contains `0^(3*j^2)` with positive exponent. -/
private theorem clearedBaileyTerm_q_zero_of_ne_zero
    (a : ℂ) (N M j : ℕ) (hj : j ≠ 0) :
    clearedBaileyTerm a 0 N M j = 0 := by
  have hexp : 3 * j ^ 2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hj)
  have hqpow : (0 : ℂ) ^ (3 * j ^ 2) = 0 := zero_pow hexp
  unfold clearedBaileyTerm entry431EvenAlphaNumerator
  rw [hqpow]
  ring

/-- At `q=0` only the `j=0` cleared term survives. This is a structural
finite-sum argument. -/
private theorem clearedBaileySum_zero_base
    (a : ℂ) (N M : ℕ) :
    clearedBaileySum a 0 N M = 1 := by
  unfold clearedBaileySum
  rw [Finset.sum_eq_single 0]
  · exact clearedBaileyTerm_q_zero_zero a N M
  · intro j _hj hj0
    exact clearedBaileyTerm_q_zero_of_ne_zero a N M j hj0
  · simp

/-- Denominator-cleared specialized Bailey pair, even outer index. No
parameter denominator is assumed nonzero. -/
theorem clearedBailey_even
    (a q : ℂ) (M : ℕ) :
    clearedBaileySum a q (2 * M) M =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
  by_cases hq : q = 0
  · subst q
    rw [clearedBaileySum_zero_base]
    norm_num only [zero_pow, mul_zero]
    rw [finiteQPoch_zero_parameter_entry431,
      finiteQPoch_zero_parameter_entry431]
    norm_num
  · exact clearedBailey_even_of_ne_zero a q hq M

/-- Denominator-cleared specialized Bailey pair, odd outer index. The same
closed value occurs; only the reciprocal terminating parameter shifts. -/
theorem clearedBailey_odd
    (a q : ℂ) (M : ℕ) :
    clearedBaileySum a q (2 * M + 1) M =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
  by_cases hq : q = 0
  · subst q
    rw [clearedBaileySum_zero_base]
    norm_num only [zero_pow, mul_zero]
    rw [finiteQPoch_zero_parameter_entry431,
      finiteQPoch_zero_parameter_entry431]
    norm_num
  · exact clearedBailey_odd_of_ne_zero a q hq M

end RNotes.PartII.Chapter04.Entry_4_3_1


