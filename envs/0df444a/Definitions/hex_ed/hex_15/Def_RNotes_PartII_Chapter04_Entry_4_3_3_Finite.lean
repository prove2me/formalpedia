-- Prove2me | Definitions.hex_ed.hex_15.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Finite
-- name    : RNotes_PartII_Chapter04_Entry_4_3_3_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:12:03.586021+00:00
-- url     : https://prove2.me/theorems/ed155a69-3b9d-5b59-b848-1faa6d85433f
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_3_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_3_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 107 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_3_Finite of the rnote repository at ff7e780a.

import Definitions.hex_9e.hex_e0.Def_RNotes_Foundation_VWPContinuation
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_6b.hex_fb.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Finite
import Mathlib.Topology.DenseEmbedding

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.3: first finite implementation slice

The printed identity contains two removable presentations.  First,
`(a*q/b;q^2)_n * b^n` is represented by a homogeneous finite product so that
`b = 0` has its limiting polynomial value.  Second, the common odd factors
of `(-b*q;q^2)_n / (-b*q;q)_n` are cancelled without division, leaving only
the genuine even `b` denominator.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_3

open RNotes

noncomputable section

/-- Genuine even `a` denominator family in Entry 4.3.3. -/
def AEvenAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0

/-- The raw base-`q` denominator on the printed left side. -/
def BRawAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-b * q) q n ≠ 0

/-- The genuine even `b` denominator family after cancelling common odd factors. -/
def BEvenAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n ≠ 0

/-- Homogeneous form of `(a*q/b;q^2)_n * b^n`. -/
noncomputable def H433 (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
    b (-a * q) (q ^ 2) n

/-- Away from `b=0`, the homogeneous numerator is the literal printed one. -/
theorem literalPoch_mul_pow_eq_H433
    (a b q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (a * q / b) (q ^ 2) n * b ^ n =
      H433 a b q n := by
  unfold H433
  have h :=
    RNotes.PartII.Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      b (-a * q) (q ^ 2) hb n
  convert h using 1 <;> (try rfl)
  ring

/-- One more homogeneous factor has exponent `2*n+1` in the original base. -/
theorem H433_succ (a b q : ℂ) (n : ℕ) :
    H433 a b q (n + 1) =
      H433 a b q n * (b - a * q ^ (2 * n + 1)) := by
  have hfactor :
      b + (-a * q) * (q ^ 2) ^ n =
        b - a * q ^ (2 * n + 1) := by
    calc
      b + (-a * q) * (q ^ 2) ^ n =
          b + (-a * q) * q ^ (2 * n) := by
            rw [(pow_mul q 2 n).symm]
      _ = b - a * q ^ (2 * n + 1) := by
        rw [show 2 * n + 1 = 1 + 2 * n by omega, pow_add]
        simp only [pow_one]
        ring
  unfold H433
  rw [RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch_succ, hfactor]

/-- At `b=0`, the removable quotient numerator has its polynomial limit. -/
theorem H433_zero_b (a q : ℂ) (n : ℕ) :
    H433 a 0 q n = (-a) ^ n * q ^ (n ^ 2) := by
  induction n with
  | zero =>
      simp [H433]
  | succ n ih =>
      rw [H433_succ, ih]
      simp only [zero_sub]
      have hsquare : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by
        ring
      rw [hsquare, pow_add, pow_succ]
      ring

/-- The numerator remaining after common odd `b` factors are cancelled. -/
noncomputable def reducedBNumerator (b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch
    (-b * q ^ (n + 1 + n % 2)) (q ^ 2) (n / 2)

/-- The genuine even `b` denominator remaining after the same cancellation. -/
noncomputable def reducedBDenominator (b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) (n / 2)

@[simp] theorem reducedBNumerator_even (b q : ℂ) (m : ℕ) :
    reducedBNumerator b q (2 * m) =
      Upstream.finiteQPoch
        (-b * q ^ (2 * m + 1)) (q ^ 2) m := by
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [reducedBNumerator, hmod, hdiv, Nat.add_zero]

@[simp] theorem reducedBDenominator_even (b q : ℂ) (m : ℕ) :
    reducedBDenominator b q (2 * m) =
      Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) m := by
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [reducedBDenominator, hdiv]

@[simp] theorem reducedBNumerator_odd (b q : ℂ) (m : ℕ) :
    reducedBNumerator b q (2 * m + 1) =
      Upstream.finiteQPoch
        (-b * q ^ (2 * m + 3)) (q ^ 2) m := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [reducedBNumerator, hmod, hdiv]

@[simp] theorem reducedBDenominator_odd (b q : ℂ) (m : ℕ) :
    reducedBDenominator b q (2 * m + 1) =
      Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [reducedBDenominator, hdiv]

/-- Even-length form of the denominator-free common-factor cancellation. -/
theorem b_ratio_cleared_even (b q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch (-b * q) (q ^ 2) (2 * m) *
        Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) m =
      Upstream.finiteQPoch (-b * q) q (2 * m) *
        Upstream.finiteQPoch
          (-b * q ^ (2 * m + 1)) (q ^ 2) m := by
  have hshift :
      (-b * q) * (q ^ 2) ^ m = -b * q ^ (m + m + 1) := by
    rw [(pow_mul q 2 m).symm]
    rw [show m + m + 1 = 1 + 2 * m by omega, pow_add]
    simp only [pow_one]
    ring
  have hadd :
      Upstream.finiteQPoch (-b * q) (q ^ 2) (2 * m) =
        Upstream.finiteQPoch (-b * q) (q ^ 2) m *
          Upstream.finiteQPoch
            (-b * q ^ (2 * m + 1)) (q ^ 2) m := by
    rw [show 2 * m = m + m by omega, finiteQPoch_add, hshift]
  have hparam : (-b * q) * q = -b * q ^ 2 := by
    ring
  have heven :
      Upstream.finiteQPoch (-b * q) q (2 * m) =
        Upstream.finiteQPoch (-b * q) (q ^ 2) m *
          Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) m := by
    simpa only [hparam] using finiteQPoch_even_odd (-b * q) q m
  rw [hadd, heven]
  ring

/-- Odd-length form of the denominator-free common-factor cancellation. -/
theorem b_ratio_cleared_odd (b q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch (-b * q) (q ^ 2) (2 * m + 1) *
        Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) m =
      Upstream.finiteQPoch (-b * q) q (2 * m + 1) *
        Upstream.finiteQPoch
          (-b * q ^ (2 * m + 3)) (q ^ 2) m := by
  have hshift :
      (-b * q) * (q ^ 2) ^ (m + 1) =
        -b * q ^ (2 * m + 3) := by
    calc
      (-b * q) * (q ^ 2) ^ (m + 1) =
          (-b * q) * q ^ (2 * (m + 1)) := by
            rw [(pow_mul q 2 (m + 1)).symm]
      _ = -b * q ^ (2 * m + 3) := by
        rw [show 2 * m + 3 = 1 + 2 * (m + 1) by omega, pow_add]
        simp only [pow_one]
        ring
  have hfactor :
      (-b * q) * (q ^ 2) ^ m =
        (-b * q) * q ^ (2 * m) := by
    rw [(pow_mul q 2 m).symm]
  have hleftSplit :
      Upstream.finiteQPoch (-b * q) (q ^ 2) (2 * m + 1) =
        Upstream.finiteQPoch (-b * q) (q ^ 2) (m + 1) *
          Upstream.finiteQPoch
            (-b * q ^ (2 * m + 3)) (q ^ 2) m := by
    rw [show 2 * m + 1 = (m + 1) + m by omega,
      finiteQPoch_add, hshift]
  have hleftHead :
      Upstream.finiteQPoch (-b * q) (q ^ 2) (m + 1) =
        Upstream.finiteQPoch (-b * q) (q ^ 2) m *
          (1 - (-b * q) * (q ^ 2) ^ m) :=
    Upstream.finiteQPoch_succ (-b * q) (q ^ 2) m
  have hparam : (-b * q) * q = -b * q ^ 2 := by
    ring
  have hbaseEven :
      Upstream.finiteQPoch (-b * q) q (2 * m) =
        Upstream.finiteQPoch (-b * q) (q ^ 2) m *
          Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) m := by
    simpa only [hparam] using finiteQPoch_even_odd (-b * q) q m
  have hbaseOdd :
      Upstream.finiteQPoch (-b * q) q (2 * m + 1) =
        (Upstream.finiteQPoch (-b * q) (q ^ 2) m *
          Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) m) *
          (1 - (-b * q) * q ^ (2 * m)) := by
    rw [Upstream.finiteQPoch_succ, hbaseEven]
  rw [hleftSplit, hleftHead, hbaseOdd, hfactor]
  ring

/-- Common odd factors are cancelled without dividing by any of them. -/
theorem b_ratio_cleared (b q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (-b * q) (q ^ 2) n *
        reducedBDenominator b q n =
      Upstream.finiteQPoch (-b * q) q n *
        reducedBNumerator b q n := by
  rcases Nat.even_or_odd' n with ⟨m, h | h⟩
  · rw [h, reducedBNumerator_even, reducedBDenominator_even]
    exact b_ratio_cleared_even b q m
  · rw [h, reducedBNumerator_odd, reducedBDenominator_odd]
    exact b_ratio_cleared_odd b q m

/-- Raw denominator regularity implies regularity of the genuine even family. -/
theorem bRawAdmissible_implies_even
    (b q : ℂ) (hraw : BRawAdmissible b q) :
    BEvenAdmissible b q := by
  intro n
  have hnon := hraw (2 * n)
  have hparam : (-b * q) * q = -b * q ^ 2 := by
    ring
  have heven := finiteQPoch_even_odd (-b * q) q n
  rw [heven] at hnon
  have hsecond :
      Upstream.finiteQPoch ((-b * q) * q) (q ^ 2) n ≠ 0 :=
    (mul_ne_zero_iff.mp hnon).2
  simpa only [hparam] using hsecond

/-- Corrected left summand after removing the raw odd `b` singularities. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  reducedBNumerator b q n *
      a ^ n * q ^ RNotesQseries.triangular n /
    (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
      reducedBDenominator b q n)

/-- Corrected right summand with the `b=0` quotient homogenized. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n *
      H433 a b q n *
      Upstream.finiteQPoch q (q ^ 2) n *
      (1 + a * q ^ (4 * n + 1)) *
      a ^ (2 * n) * q ^ (4 * n ^ 2 + n)) /
    (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)

/-- The polynomial head-factor identity underlying the VWP normalization. -/
private theorem vwpContinuation_head_bridge
    (x Q : ℂ) (n : ℕ) :
    (1 - x) *
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x Q n =
      Upstream.finiteQPoch x Q n *
        (1 - x * Q ^ (2 * n)) := by
  cases n with
  | zero =>
      simp [RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  | succ n =>
      simp only [RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
      rw [finiteQPoch_succ_head]
      ring

/-- Division-free specialized VWP identity producing `1+a*q^(4*n+1)`. -/
theorem vwp433_normalization (a q : ℂ) (n : ℕ) :
    (1 + a * q) *
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (-a * q) (q ^ 2) n *
        Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n =
      (1 + a * q ^ (4 * n + 1)) *
        Upstream.finiteQPoch (-a * q) q (2 * n) := by
  have hv := vwpContinuation_head_bridge (-a * q) (q ^ 2) n
  have hbase :
      (q ^ 2) ^ (2 * n) = q ^ (4 * n) := by
    calc
      (q ^ 2) ^ (2 * n) = q ^ (2 * (2 * n)) := by
        rw [(pow_mul q 2 (2 * n)).symm]
      _ = q ^ (4 * n) := by
        congr 1
        omega
  have hhigh :
      (-a * q) * (q ^ 2) ^ (2 * n) =
        -a * q ^ (4 * n + 1) := by
    rw [hbase, pow_succ]
    ring
  have hfactor :
      1 - (-a * q) * (q ^ 2) ^ (2 * n) =
        1 + a * q ^ (4 * n + 1) := by
    rw [hhigh]
    ring
  have hparam : (-a * q) * q = -a * q ^ 2 := by
    ring
  have heven :
      Upstream.finiteQPoch (-a * q) q (2 * n) =
        Upstream.finiteQPoch (-a * q) (q ^ 2) n *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n := by
    simpa only [hparam] using finiteQPoch_even_odd (-a * q) q n
  calc
    (1 + a * q) *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n =
        ((1 - (-a * q)) *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n) *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n := by
      ring
    _ =
        (Upstream.finiteQPoch (-a * q) (q ^ 2) n *
          (1 + a * q ^ (4 * n + 1))) *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n := by
      rw [hv, hfactor]
    _ =
        (1 + a * q ^ (4 * n + 1)) *
          (Upstream.finiteQPoch (-a * q) (q ^ 2) n *
            Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n) := by
      ring
    _ =
        (1 + a * q ^ (4 * n + 1)) *
          Upstream.finiteQPoch (-a * q) q (2 * n) := by
      rw [← heven]

/-- Euler's finite product split into odd and even exponent classes. -/
theorem euler_even_odd (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q q (2 * n) =
      Upstream.finiteQPoch q (q ^ 2) n *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  have h := finiteQPoch_even_odd q q n
  simpa [pow_two] using h

/-- Even Bailey coefficient forced by the specialized right-hand summand. -/
noncomputable def entry433EvenAlpha
    (a b q : ℂ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n *
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
        (-a * q) (q ^ 2) n *
      H433 a b q n * q ^ (2 * n ^ 2)) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)

/-- Full Bailey alpha sequence; odd coefficients vanish. -/
noncomputable def entry433Alpha
    (a b q : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then
    entry433EvenAlpha a b q (n / 2)
  else
    0

@[simp] theorem entry433Alpha_even (a b q : ℂ) (n : ℕ) :
    entry433Alpha a b q (2 * n) = entry433EvenAlpha a b q n := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  unfold entry433Alpha
  rw [if_pos hmod, hdiv]

@[simp] theorem entry433Alpha_odd (a b q : ℂ) (n : ℕ) :
    entry433Alpha a b q (2 * n + 1) = 0 := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  unfold entry433Alpha
  rw [if_neg hmod]

/-- Beta coefficient whose limiting Bailey weight is the corrected left term. -/
noncomputable def entry433Beta
    (a b q : ℂ) (n : ℕ) : ℂ :=
  reducedBNumerator b q n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
      reducedBDenominator b q n)

/-! ## Source-domain regression checks -/

/-- `q=1/2, a=-4` makes the first genuine even `a` denominator vanish. -/
theorem a_pole_regression :
    ¬ AEvenAdmissible (-4 : ℂ) (1 / 2 : ℂ) := by
  intro h
  have h1 := h 1
  norm_num [Upstream.finiteQPoch] at h1

/-- At `q=1/2, b=-2`, the raw odd factor is `0/0`, while the reduced ratio is `1`. -/
theorem removable_odd_b_regression :
    Upstream.finiteQPoch
        (-(-2 : ℂ) * (1 / 2 : ℂ)) ((1 / 2 : ℂ) ^ 2) 1 = 0 ∧
      Upstream.finiteQPoch
        (-(-2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) 1 = 0 ∧
      reducedBNumerator (-2 : ℂ) (1 / 2 : ℂ) 1 = 1 ∧
      reducedBDenominator (-2 : ℂ) (1 / 2 : ℂ) 1 = 1 := by
  norm_num [Upstream.finiteQPoch, reducedBNumerator, reducedBDenominator]

/-- At `q=1/2, b=-4`, an even `b` factor remains in the corrected denominator. -/
theorem genuine_even_b_regression :
    reducedBDenominator (-4 : ℂ) (1 / 2 : ℂ) 2 = 0 ∧
      reducedBNumerator (-4 : ℂ) (1 / 2 : ℂ) 2 ≠ 0 := by
  norm_num [Upstream.finiteQPoch, reducedBNumerator, reducedBDenominator]

/-- The same point is therefore excluded by the genuine even `b` condition. -/
theorem genuine_even_b_not_admissible :
    ¬ BEvenAdmissible (-4 : ℂ) (1 / 2 : ℂ) := by
  intro h
  have h1 := h 1
  norm_num [Upstream.finiteQPoch] at h1

/-- The homogeneous continuation has the nonzero limiting value at `b=0`. -/
theorem b_zero_regression :
    H433 1 0 (1 / 2 : ℂ) 1 = -(1 / 2 : ℂ) := by
  rw [H433_zero_b]
  norm_num

/-- Lean's totalized literal quotient at `b=0` is not the homogeneous continuation. -/
theorem b_zero_totalized_regression :
    Upstream.finiteQPoch
        (((1 : ℂ) * (1 / 2 : ℂ)) / 0) ((1 / 2 : ℂ) ^ 2) 1 *
        (0 : ℂ) ^ 1 ≠
      H433 1 0 (1 / 2 : ℂ) 1 := by
  rw [H433_zero_b]
  norm_num [Upstream.finiteQPoch]

/-- A common finite product clearing every denominator in the parity-split
Bailey relation at outer index `N` and half-index `M`. -/
noncomputable def entry433CommonDenominator
    (a b q : ℂ) (N M : ℕ) : ℂ :=
  Upstream.finiteQPoch q q N *
    Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * M) *
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
    Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) M

/-- The missing base-`q²` Euler factors after extracting the first `j`
factors from the common denominator. -/
noncomputable def entry433EulerTail
    (q : ℂ) (M j : ℕ) : ℂ :=
  Upstream.finiteQPoch ((q ^ 2) ^ (j + 1)) (q ^ 2) (M - j)

/-- The shifted `b`-product tail left after clearing the even denominator at
summation index `j`. -/
noncomputable def entry433BTail
    (b q : ℂ) (M j : ℕ) : ℂ :=
  Upstream.finiteQPoch
    ((-b * q ^ 2) * (q ^ 2) ^ j) (q ^ 2) (M - j)

/-- The base-`q` Euler block complementary to the Bailey denominator at
summation index `2*j`. -/
noncomputable def entry433QTail
    (q : ℂ) (N j : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ (N - 2 * j + 1)) q (2 * j)

/-- The shifted `a`-product block complementary to the second Bailey
denominator after parity reduction. -/
noncomputable def entry433ATail
    (a q : ℂ) (N M j : ℕ) : ℂ :=
  Upstream.finiteQPoch
    ((-a * q ^ 2) * q ^ (N + 2 * j)) q (2 * (M - j))

/-- Denominator-free numerator of the even Entry 4.3.3 Bailey coefficient. -/
noncomputable def entry433EvenAlphaNumerator
    (a b q : ℂ) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j *
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
      (-a * q) (q ^ 2) j *
    H433 a b q j * q ^ (2 * j ^ 2)

/-- One denominator-cleared summand in the finite parity certificate. -/
noncomputable def entry433ClearedTerm
    (a b q : ℂ) (N M j : ℕ) : ℂ :=
  entry433EvenAlphaNumerator a b q j *
    entry433EulerTail q M j *
    entry433BTail b q M j *
    entry433QTail q N j *
    entry433ATail a q N M j

/-- The finite sum of cleared terms through half-index `M`. -/
noncomputable def entry433ClearedSum
    (a b q : ℂ) (N M : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (M + 1), entry433ClearedTerm a b q N M j

/-- Closed product obtained from the cleared Bailey relation at even index
`N=2*M`. -/
noncomputable def entry433ClearedTargetEven
    (a b q : ℂ) (M : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
    Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) (2 * M) *
    Upstream.finiteQPoch
      ((-b * q) * (q ^ 2) ^ M) (q ^ 2) M

/-- Closed product obtained from the cleared Bailey relation at odd index
`N=2*M+1`. -/
noncomputable def entry433ClearedTargetOdd
    (a b q : ℂ) (M : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
    Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) (2 * M) *
    Upstream.finiteQPoch
      ((-b * q) * (q ^ 2) ^ (M + 1)) (q ^ 2) M

@[simp] theorem entry433EvenAlpha_eq_numerator
    (a b q : ℂ) (j : ℕ) :
    entry433EvenAlpha a b q j =
      entry433EvenAlphaNumerator a b q j /
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
          Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) j) := by
  rfl

/-! ### Prefix/tail factorizations for the common denominator -/

private theorem entry433EulerTail_split
    (q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) M =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
        entry433EulerTail q M j := by
  have h := finiteQPoch_add (q ^ 2) (q ^ 2) j (M - j)
  have hlen : j + (M - j) = M := by omega
  have hshift :
      (q ^ 2) * (q ^ 2) ^ j = (q ^ 2) ^ (j + 1) := by
    rw [pow_succ']
    ring
  rw [hlen, hshift] at h
  simpa [entry433EulerTail] using h

private theorem entry433BTail_split
    (b q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) M =
      Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) j *
        entry433BTail b q M j := by
  have h := finiteQPoch_add (-b * q ^ 2) (q ^ 2) j (M - j)
  have hlen : j + (M - j) = M := by omega
  rw [hlen] at h
  simpa [entry433BTail] using h

private theorem entry433QTail_split
    (q : ℂ) (N j : ℕ) (hjN : 2 * j ≤ N) :
    Upstream.finiteQPoch q q N =
      Upstream.finiteQPoch q q (N - 2 * j) *
        entry433QTail q N j := by
  have h := finiteQPoch_add q q (N - 2 * j) (2 * j)
  have hlen : N - 2 * j + 2 * j = N := Nat.sub_add_cancel hjN
  have hshift :
      q * q ^ (N - 2 * j) = q ^ (N - 2 * j + 1) := by
    rw [pow_succ']
  rw [hlen, hshift] at h
  simpa [entry433QTail] using h

private theorem entry433ATail_split
    (a q : ℂ) (N M j : ℕ) (hj : j ≤ M) :
    Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * M) =
      Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * j) *
        entry433ATail a q N M j := by
  have h := finiteQPoch_add
    (-a * q ^ 2) q (N + 2 * j) (2 * (M - j))
  have hlen : N + 2 * j + 2 * (M - j) = N + 2 * M := by omega
  rw [hlen] at h
  simpa [entry433ATail] using h

/-- Pure polynomial clearing of one even Bailey summand. -/
theorem entry433ClearedTerm_certificate
    (a b q : ℂ) (N M j : ℕ)
    (hNM : 2 * M ≤ N) (hj : j ≤ M) :
    entry433CommonDenominator a b q N M *
        entry433EvenAlphaNumerator a b q j =
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
          Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) j *
          Upstream.finiteQPoch q q (N - 2 * j) *
          Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * j)) *
        entry433ClearedTerm a b q N M j := by
  have hjN : 2 * j ≤ N := by omega
  have hE := entry433EulerTail_split q M j hj
  have hB := entry433BTail_split b q M j hj
  have hQ := entry433QTail_split q N j hjN
  have hA := entry433ATail_split a q N M j hj
  unfold entry433CommonDenominator entry433ClearedTerm
  rw [hQ, hA, hE, hB]
  ring

/-! ### Even/odd finite-product interlacing -/

private theorem finiteQPoch_even_odd_succ433
    (x q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x q (2 * n + 1) =
      Upstream.finiteQPoch x (q ^ 2) (n + 1) *
        Upstream.finiteQPoch (x * q) (q ^ 2) n := by
  rw [show 2 * n + 1 = 2 * n + 1 by omega,
    Upstream.finiteQPoch_succ, finiteQPoch_even_odd,
    Upstream.finiteQPoch_succ]
  have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by
    rw [(pow_mul q 2 n).symm]
  rw [hpow]
  ring

private theorem entry433QTail_even_split
    (q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    entry433QTail q (2 * M) j =
      Upstream.finiteQPoch
          (q * (q ^ 2) ^ (M - j)) (q ^ 2) j *
        Upstream.finiteQPoch
          ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j := by
  have hstart :
      q ^ (2 * M - 2 * j + 1) =
        q * (q ^ 2) ^ (M - j) := by
    calc
      q ^ (2 * M - 2 * j + 1) = q ^ (2 * (M - j) + 1) := by
        congr 1
        omega
      _ = q * q ^ (2 * (M - j)) := by rw [pow_succ']
      _ = q * (q ^ 2) ^ (M - j) := by rw [pow_mul]
  have hnext :
      (q * (q ^ 2) ^ (M - j)) * q =
        (q ^ 2) ^ (M - j + 1) := by
    rw [pow_succ']
    ring
  unfold entry433QTail
  rw [finiteQPoch_even_odd, hstart, hnext]

private theorem entry433QTail_odd_split
    (q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    entry433QTail q (2 * M + 1) j =
      Upstream.finiteQPoch
          (q * (q ^ 2) ^ (M + 1 - j)) (q ^ 2) j *
        Upstream.finiteQPoch
          ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j := by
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
  unfold entry433QTail
  rw [finiteQPoch_even_odd, hstart, hnext]
  ring

private theorem entry433ATail_even_split
    (a q : ℂ) (M j : ℕ) :
    entry433ATail a q (2 * M) M j =
      Upstream.finiteQPoch
          (-a * (q ^ 2) ^ (M + j + 1)) (q ^ 2) (M - j) *
        Upstream.finiteQPoch
          ((-a * q) * (q ^ 2) ^ (M + j + 1))
          (q ^ 2) (M - j) := by
  have hstart :
      (-a * q ^ 2) * q ^ (2 * M + 2 * j) =
        -a * (q ^ 2) ^ (M + j + 1) := by
    calc
      (-a * q ^ 2) * q ^ (2 * M + 2 * j) =
          -a * q ^ (2 + (2 * M + 2 * j)) := by
        rw [pow_add]
        ring
      _ = -a * q ^ (2 * (M + j + 1)) := by
        congr 2
        ring
      _ = -a * (q ^ 2) ^ (M + j + 1) := by rw [pow_mul]
  have hnext :
      (-a * (q ^ 2) ^ (M + j + 1)) * q =
        (-a * q) * (q ^ 2) ^ (M + j + 1) := by ring
  unfold entry433ATail
  rw [finiteQPoch_even_odd, hstart, hnext]

private theorem entry433ATail_odd_split
    (a q : ℂ) (M j : ℕ) :
    entry433ATail a q (2 * M + 1) M j =
      Upstream.finiteQPoch
          (-a * (q ^ 2) ^ (M + j + 2)) (q ^ 2) (M - j) *
        Upstream.finiteQPoch
          ((-a * q) * (q ^ 2) ^ (M + j + 1))
          (q ^ 2) (M - j) := by
  have hstart :
      (-a * q ^ 2) * q ^ (2 * M + 1 + 2 * j) =
        (-a * q) * (q ^ 2) ^ (M + j + 1) := by
    calc
      (-a * q ^ 2) * q ^ (2 * M + 1 + 2 * j) =
          -a * q ^ (2 + (2 * M + 1 + 2 * j)) := by
        rw [pow_add]
        ring
      _ = -a * q ^ (1 + 2 * (M + j + 1)) := by
        congr 2
        ring
      _ = (-a * q) * (q ^ 2) ^ (M + j + 1) := by
        rw [pow_add, pow_one, pow_mul]
        ring
  have hnext :
      ((-a * q) * (q ^ 2) ^ (M + j + 1)) * q =
        -a * (q ^ 2) ^ (M + j + 2) := by
    rw [pow_succ']
    ring
  unfold entry433ATail
  rw [finiteQPoch_even_odd, hstart, hnext]
  ring

/-! ### Reciprocal-parameter reversals and homogeneous blocks -/

private theorem entry433_choose_two_succ (j : ℕ) :
    Nat.choose (j + 1) 2 = Nat.choose j 2 + j := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

private theorem entry433_two_choose_add (j : ℕ) :
    2 * Nat.choose j 2 + j = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [entry433_choose_two_succ]
      calc
        2 * (Nat.choose j 2 + j) + (j + 1) =
            (2 * Nat.choose j 2 + j) + (2 * j + 1) := by ring
        _ = j ^ 2 + (2 * j + 1) := by rw [ih]
        _ = (j + 1) ^ 2 := by ring

private theorem entry433ReverseBlock_eq_tail
    (r : ℂ) (M j : ℕ) (hj : j ≤ M) :
    (∏ k ∈ Finset.range j, (r ^ M - r ^ k)) =
      (-1 : ℂ) ^ j * r ^ Nat.choose j 2 *
        Upstream.finiteQPoch (r ^ (M - j + 1)) r j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hjM : j ≤ M := by omega
      have hdiff :
          r ^ M - r ^ j = -r ^ j * (1 - r ^ (M - j)) := by
        rw [show r ^ M = r ^ j * r ^ (M - j) by
          rw [← pow_add, Nat.add_sub_of_le hjM]]
        ring
      have hstart : M - (j + 1) + 1 = M - j := by omega
      rw [Finset.prod_range_succ, ih hjM, hdiff,
        entry433_choose_two_succ, hstart, finiteQPoch_succ_head]
      have hshift : r ^ (M - j) * r = r ^ (M - j + 1) := by
        rw [pow_succ]
      rw [hshift, pow_add, pow_succ]
      ring

private theorem entry433_qScaledPoch_reverse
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
        have hcancel : r ^ L * (q / r ^ L) = q := by
          field_simp [hrL]
        have hrLsplit :
            r ^ L = r ^ (j + 1) * r ^ (L - j - 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          r ^ L * (1 - (q / r ^ L) * r ^ j) =
              r ^ L - (r ^ L * (q / r ^ L)) * r ^ j := by ring
          _ = r ^ L - q * r ^ j := by rw [hcancel]
          _ = -q * r ^ j * (1 - q * r ^ (L - j - 1)) := by
            rw [hrLsplit, pow_succ]
            dsimp [r]
            ring
      dsimp [r] at hstep
      have hsign :
          (-1 : ℂ) ^ (j + 1) = (-1 : ℂ) ^ j * (-1 : ℂ) := by
        exact pow_succ (-1 : ℂ) j
      have hqsucc : q ^ (j + 1) = q ^ j * q := by
        exact pow_succ q j
      have hchoosePow :
          (q ^ 2) ^ Nat.choose (j + 1) 2 =
            (q ^ 2) ^ Nat.choose j 2 * (q ^ 2) ^ j := by
        rw [entry433_choose_two_succ, pow_add]
      rw [show L * (j + 1) = L * j + L by ring, pow_add,
        Upstream.finiteQPoch_succ]
      calc
        (q ^ 2) ^ (L * j) * (q ^ 2) ^ L *
              (Upstream.finiteQPoch (q / (q ^ 2) ^ L) (q ^ 2) j *
                (1 - q / (q ^ 2) ^ L * (q ^ 2) ^ j)) =
            ((q ^ 2) ^ (L * j) *
                Upstream.finiteQPoch (q / (q ^ 2) ^ L) (q ^ 2) j) *
              ((q ^ 2) ^ L *
                (1 - q / (q ^ 2) ^ L * (q ^ 2) ^ j)) := by ring
        _ = ((-1 : ℂ) ^ j * q ^ j *
              (q ^ 2) ^ Nat.choose j 2 *
              Upstream.finiteQPoch
                (q * (q ^ 2) ^ (L - j)) (q ^ 2) j) *
              (-q * (q ^ 2) ^ j *
                (1 - q * (q ^ 2) ^ (L - j - 1))) := by
          rw [hih, hstep]
        _ = (-1 : ℂ) ^ (j + 1) * q ^ (j + 1) *
              (q ^ 2) ^ Nat.choose (j + 1) 2 *
              Upstream.finiteQPoch
                (q * (q ^ 2) ^ (L - (j + 1))) (q ^ 2) (j + 1) := by
          rw [hhead, hsign, hqsucc, hchoosePow]
          ring

private theorem entry433ReciprocalTail_homogeneous_aux
    (c q : ℂ) (hq : q ≠ 0) (L j n : ℕ) :
    let r : ℂ := q ^ 2
    r ^ (L * n) *
        (∏ k ∈ Finset.range n,
          (q / r ^ L - (c * q) * r ^ (j + k + 1))) =
      q ^ n * Upstream.finiteQPoch (c * r ^ (L + j + 1)) r n := by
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
                (c * q) * (q ^ 2) ^ (j + n + 1)) =
            q *
              (1 - (c * (q ^ 2) ^ (L + j + 1)) *
                (q ^ 2) ^ n) := by
        calc
          (q ^ 2) ^ L *
                (q / (q ^ 2) ^ L -
                  (c * q) * (q ^ 2) ^ (j + n + 1)) =
              (q ^ 2) ^ L * (q / (q ^ 2) ^ L) -
                (q ^ 2) ^ L *
                  ((c * q) * (q ^ 2) ^ (j + n + 1)) := by ring
          _ = q - (q ^ 2) ^ L *
                ((c * q) * (q ^ 2) ^ (j + n + 1)) := by rw [hcancel]
          _ = q - c * q * (q ^ 2) ^ (L + j + n + 1) := by
            rw [show L + j + n + 1 = L + (j + n + 1) by omega,
              pow_add]
            ring
          _ = q *
                (1 - (c * (q ^ 2) ^ (L + j + 1)) *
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
                    c * q * (q ^ 2) ^ (j + k + 1))) *
                (q / (q ^ 2) ^ L -
                  c * q * (q ^ 2) ^ (j + n + 1))) =
            ((q ^ 2) ^ (L * n) *
              (∏ k ∈ Finset.range n,
                (q / (q ^ 2) ^ L -
                  c * q * (q ^ 2) ^ (j + k + 1)))) *
              ((q ^ 2) ^ L *
                (q / (q ^ 2) ^ L -
                  c * q * (q ^ 2) ^ (j + n + 1))) := by ring
        _ = (q ^ n *
              Upstream.finiteQPoch
                (c * (q ^ 2) ^ (L + j + 1)) (q ^ 2) n) *
              (q * (1 -
                c * (q ^ 2) ^ (L + j + 1) * (q ^ 2) ^ n)) := by
          rw [ih, hfactor]
        _ = q ^ n * q *
              (Upstream.finiteQPoch
                (c * (q ^ 2) ^ (L + j + 1)) (q ^ 2) n *
                (1 - c * (q ^ 2) ^ (L + j + 1) *
                  (q ^ 2) ^ n)) := by ring

private theorem entry433BProduct_homogeneous_aux
    (a b q : ℂ) (hb : b ≠ 0) (j n : ℕ) :
    b ^ n *
        (∏ k ∈ Finset.range n,
          (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1))) =
      (a * q) ^ n *
        Upstream.finiteQPoch
          ((-b * q ^ 2) * (q ^ 2) ^ j) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hcancel : b * (a * q / b) = a * q := by
        field_simp [hb]
      have hpow :
          (q ^ 2) ^ (j + n + 1) =
            q ^ 2 * (q ^ 2) ^ j * (q ^ 2) ^ n := by
        calc
          (q ^ 2) ^ (j + n + 1) =
              (q ^ 2) ^ (1 + j + n) := by congr 1 <;> omega
          _ = (q ^ 2) ^ 1 * (q ^ 2) ^ j * (q ^ 2) ^ n := by
            rw [pow_add, pow_add]
          _ = q ^ 2 * (q ^ 2) ^ j * (q ^ 2) ^ n := by
            rw [pow_one]
      have hfactor :
          b * (a * q / b - (-a * q) * (q ^ 2) ^ (j + n + 1)) =
            (a * q) *
              (1 - ((-b * q ^ 2) * (q ^ 2) ^ j) * (q ^ 2) ^ n) := by
        calc
          b * (a * q / b - (-a * q) * (q ^ 2) ^ (j + n + 1)) =
              b * (a * q / b) -
                b * ((-a * q) * (q ^ 2) ^ (j + n + 1)) := by ring
          _ = a * q - b * ((-a * q) * (q ^ 2) ^ (j + n + 1)) := by
            rw [hcancel]
          _ = (a * q) *
                (1 - ((-b * q ^ 2) * (q ^ 2) ^ j) * (q ^ 2) ^ n) := by
            rw [hpow]
            ring
      rw [Finset.prod_range_succ, pow_succ,
        Upstream.finiteQPoch_succ, pow_succ]
      calc
        b ^ n * b *
              ((∏ k ∈ Finset.range n,
                (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1))) *
                (a * q / b - (-a * q) * (q ^ 2) ^ (j + n + 1))) =
            (b ^ n *
              (∏ k ∈ Finset.range n,
                (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1)))) *
              (b *
                (a * q / b - (-a * q) * (q ^ 2) ^ (j + n + 1))) := by
          ring
        _ = ((a * q) ^ n *
              Upstream.finiteQPoch
                ((-b * q ^ 2) * (q ^ 2) ^ j) (q ^ 2) n) *
              ((a * q) *
                (1 - ((-b * q ^ 2) * (q ^ 2) ^ j) * (q ^ 2) ^ n)) := by
          rw [ih, hfactor]
        _ = (a * q) ^ n * (a * q) *
              (Upstream.finiteQPoch
                ((-b * q ^ 2) * (q ^ 2) ^ j) (q ^ 2) n *
                (1 - ((-b * q ^ 2) * (q ^ 2) ^ j) *
                  (q ^ 2) ^ n)) := by ring

private theorem entry433BBlock_homogeneous
    (a b q : ℂ) (hb : b ≠ 0) (M j : ℕ) (hj : j ≤ M) :
    b ^ M *
        Upstream.finiteQPoch (a * q / b) (q ^ 2) j *
        (∏ k ∈ Finset.range (M - j),
          (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1))) =
      H433 a b q j * (a * q) ^ (M - j) *
        entry433BTail b q M j := by
  have hfront := literalPoch_mul_pow_eq_H433 a b q hb j
  have htail := entry433BProduct_homogeneous_aux a b q hb j (M - j)
  have hM : M = j + (M - j) := by omega
  have hMpow : b ^ M = b ^ j * b ^ (M - j) := by
    exact (congrArg (fun n : ℕ => b ^ n) hM).trans (pow_add b j (M - j))
  rw [hMpow]
  calc
    b ^ j * b ^ (M - j) *
          Upstream.finiteQPoch (a * q / b) (q ^ 2) j *
          (∏ k ∈ Finset.range (M - j),
            (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1))) =
        (Upstream.finiteQPoch (a * q / b) (q ^ 2) j * b ^ j) *
          (b ^ (M - j) *
            (∏ k ∈ Finset.range (M - j),
              (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1)))) := by
      ring
    _ = H433 a b q j *
          ((a * q) ^ (M - j) *
            Upstream.finiteQPoch
              ((-b * q ^ 2) * (q ^ 2) ^ j) (q ^ 2) (M - j)) := by
      rw [hfront, htail]
    _ = H433 a b q j * (a * q) ^ (M - j) *
        entry433BTail b q M j := by
      unfold entry433BTail
      ring

private theorem entry433CBlock_homogeneous
    (a q : ℂ) (hq : q ≠ 0) (L M j : ℕ)
    (hj : j ≤ M) (hjL : j ≤ L) :
    (q ^ 2) ^ (L * M) *
        Upstream.finiteQPoch (q / (q ^ 2) ^ L) (q ^ 2) j *
        (∏ k ∈ Finset.range (M - j),
          (q / (q ^ 2) ^ L -
            (-a * q) * (q ^ 2) ^ (j + k + 1))) =
      (-1 : ℂ) ^ j * q ^ M * (q ^ 2) ^ Nat.choose j 2 *
        Upstream.finiteQPoch
          (q * (q ^ 2) ^ (L - j)) (q ^ 2) j *
        Upstream.finiteQPoch
          (-a * (q ^ 2) ^ (L + j + 1)) (q ^ 2) (M - j) := by
  have hfront := entry433_qScaledPoch_reverse q hq L j hjL
  have htail := entry433ReciprocalTail_homogeneous_aux
    (-a) q hq L j (M - j)
  have hM : M = j + (M - j) := by omega
  have hscale : L * M = L * j + L * (M - j) := by
    calc
      L * M = L * (j + (M - j)) := congrArg (fun n : ℕ => L * n) hM
      _ = L * j + L * (M - j) := Nat.mul_add L j (M - j)
  have hqpow : q ^ j * q ^ (M - j) = q ^ M := by
    rw [← pow_add]
    congr 1
    omega
  rw [hscale, pow_add]
  calc
    (q ^ 2) ^ (L * j) * (q ^ 2) ^ (L * (M - j)) *
          Upstream.finiteQPoch (q / (q ^ 2) ^ L) (q ^ 2) j *
          (∏ k ∈ Finset.range (M - j),
            (q / (q ^ 2) ^ L -
              (-a * q) * (q ^ 2) ^ (j + k + 1))) =
        ((q ^ 2) ^ (L * j) *
          Upstream.finiteQPoch (q / (q ^ 2) ^ L) (q ^ 2) j) *
        ((q ^ 2) ^ (L * (M - j)) *
          (∏ k ∈ Finset.range (M - j),
            (q / (q ^ 2) ^ L -
              (-a * q) * (q ^ 2) ^ (j + k + 1)))) := by
      ring
    _ = ((-1 : ℂ) ^ j * q ^ j * (q ^ 2) ^ Nat.choose j 2 *
          Upstream.finiteQPoch
            (q * (q ^ 2) ^ (L - j)) (q ^ 2) j) *
        (q ^ (M - j) *
          Upstream.finiteQPoch
            (-a * (q ^ 2) ^ (L + j + 1)) (q ^ 2) (M - j)) := by
      rw [hfront, htail]
    _ = (-1 : ℂ) ^ j * q ^ M * (q ^ 2) ^ Nat.choose j 2 *
        Upstream.finiteQPoch
          (q * (q ^ 2) ^ (L - j)) (q ^ 2) j *
        Upstream.finiteQPoch
          (-a * (q ^ 2) ^ (L + j + 1)) (q ^ 2) (M - j) := by
      rw [← hqpow]
      ring

private theorem entry433_specialization_scalar
    (a q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    (a * q) ^ (M - j) *
        ((-1 : ℂ) ^ j * q ^ M * (q ^ 2) ^ Nat.choose j 2) *
        ((-a * q) ^ j * (q ^ 2) ^ j) *
        ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2) =
      a ^ M * q ^ (2 * M) *
        ((-1 : ℂ) ^ j * q ^ (2 * j ^ 2)) := by
  have hneg :
      (-a : ℂ) ^ j = (-1 : ℂ) ^ j * a ^ j := by
    rw [show (-a : ℂ) = (-1 : ℂ) * a by ring, mul_pow]
  have hsign :
      (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have haPow : a ^ (M - j) * a ^ j = a ^ M := by
    rw [← pow_add]
    congr 1
    omega
  have hrChoose :
      (q ^ 2) ^ Nat.choose j 2 = q ^ (2 * Nat.choose j 2) := by
    rw [(pow_mul q 2 (Nat.choose j 2)).symm]
  have hrj : (q ^ 2) ^ j = q ^ (2 * j) := by
    rw [(pow_mul q 2 j).symm]
  have hexp :
      (M - j) + M + 2 * Nat.choose j 2 + j + 2 * j +
          2 * Nat.choose j 2 =
        2 * M + 2 * j ^ 2 := by
    have hc := entry433_two_choose_add j
    omega
  simp only [mul_pow]
  rw [hneg, hrChoose, hrj]
  calc
    a ^ (M - j) * q ^ (M - j) *
          ((-1 : ℂ) ^ j * q ^ M * q ^ (2 * Nat.choose j 2)) *
          (((-1 : ℂ) ^ j * a ^ j) * q ^ j * q ^ (2 * j)) *
          ((-1 : ℂ) ^ j * q ^ (2 * Nat.choose j 2)) =
        ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j *
          (a ^ (M - j) * a ^ j) *
          (q ^ (M - j) * q ^ M * q ^ (2 * Nat.choose j 2) *
            q ^ j * q ^ (2 * j) * q ^ (2 * Nat.choose j 2)) := by
      ring
    _ = (-1 : ℂ) ^ j * a ^ M *
          q ^ ((M - j) + M + 2 * Nat.choose j 2 + j + 2 * j +
            2 * Nat.choose j 2) := by
      rw [hsign, haPow]
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      ring
    _ = a ^ M * q ^ (2 * M) *
        ((-1 : ℂ) ^ j * q ^ (2 * j ^ 2)) := by
      rw [hexp, pow_add]
      ring

private theorem entry433SixTerm_specialize_scaled
    (a b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0)
    (L N M j : ℕ) (hj : j ≤ M) (hjL : j ≤ L)
    (hQsplit :
      entry433QTail q N j =
        Upstream.finiteQPoch
            (q * (q ^ 2) ^ (L - j)) (q ^ 2) j *
          Upstream.finiteQPoch
            ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j)
    (hAsplit :
      entry433ATail a q N M j =
        Upstream.finiteQPoch
            (-a * (q ^ 2) ^ (L + j + 1)) (q ^ 2) (M - j) *
          Upstream.finiteQPoch
            ((-a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j)) :
    (b ^ M * (q ^ 2) ^ (L * M)) *
        RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedTerm
          (-a * q) (a * q / b) (q / (q ^ 2) ^ L) (q ^ 2) M j =
      (a ^ M * q ^ (2 * M)) * entry433ClearedTerm a b q N M j := by
  have hB := entry433BBlock_homogeneous a b q hb M j hj
  have hC := entry433CBlock_homogeneous a q hq L M j hj hjL
  have hR := entry433ReverseBlock_eq_tail (q ^ 2) M j hj
  have hscalar := entry433_specialization_scalar a q M j hj
  rw [RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedTerm_expanded]
  calc
    (b ^ M * (q ^ 2) ^ (L * M)) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (-a * q) (q ^ 2) j *
            Upstream.finiteQPoch (a * q / b) (q ^ 2) j *
            Upstream.finiteQPoch (q / (q ^ 2) ^ L) (q ^ 2) j *
            (-a * q) ^ j * (q ^ 2) ^ j *
            (∏ k ∈ Finset.range j,
              ((q ^ 2) ^ M - (q ^ 2) ^ k)) *
            (∏ k ∈ Finset.range (M - j),
              (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1))) *
            (∏ k ∈ Finset.range (M - j),
              (q / (q ^ 2) ^ L -
                (-a * q) * (q ^ 2) ^ (j + k + 1))) *
            Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
              (q ^ 2) (M - j) *
            Upstream.finiteQPoch
              ((-a * q) * (q ^ 2) ^ (M + j + 1))
              (q ^ 2) (M - j)) =
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) j *
          (b ^ M * Upstream.finiteQPoch (a * q / b) (q ^ 2) j *
            (∏ k ∈ Finset.range (M - j),
              (a * q / b - (-a * q) * (q ^ 2) ^ (j + k + 1)))) *
          ((q ^ 2) ^ (L * M) *
            Upstream.finiteQPoch (q / (q ^ 2) ^ L) (q ^ 2) j *
            (∏ k ∈ Finset.range (M - j),
              (q / (q ^ 2) ^ L -
                (-a * q) * (q ^ 2) ^ (j + k + 1)))) *
          ((-a * q) ^ j * (q ^ 2) ^ j) *
          (∏ k ∈ Finset.range j,
            ((q ^ 2) ^ M - (q ^ 2) ^ k)) *
          Upstream.finiteQPoch ((q ^ 2) ^ (j + 1))
            (q ^ 2) (M - j) *
          Upstream.finiteQPoch
            ((-a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) := by
      ring
    _ = RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) j *
          (H433 a b q j * (a * q) ^ (M - j) *
            entry433BTail b q M j) *
          ((-1 : ℂ) ^ j * q ^ M * (q ^ 2) ^ Nat.choose j 2 *
            Upstream.finiteQPoch
              (q * (q ^ 2) ^ (L - j)) (q ^ 2) j *
            Upstream.finiteQPoch
              (-a * (q ^ 2) ^ (L + j + 1))
              (q ^ 2) (M - j)) *
          ((-a * q) ^ j * (q ^ 2) ^ j) *
          ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2 *
            Upstream.finiteQPoch
              ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j) *
          entry433EulerTail q M j *
          Upstream.finiteQPoch
            ((-a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j) := by
      rw [hB, hC, hR]
      rfl
    _ = (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) j *
          H433 a b q j * entry433BTail b q M j *
          Upstream.finiteQPoch
            (q * (q ^ 2) ^ (L - j)) (q ^ 2) j *
          Upstream.finiteQPoch
            (-a * (q ^ 2) ^ (L + j + 1))
            (q ^ 2) (M - j) *
          Upstream.finiteQPoch
            ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j *
          entry433EulerTail q M j *
          Upstream.finiteQPoch
            ((-a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j)) *
        ((a * q) ^ (M - j) *
          ((-1 : ℂ) ^ j * q ^ M * (q ^ 2) ^ Nat.choose j 2) *
          ((-a * q) ^ j * (q ^ 2) ^ j) *
          ((-1 : ℂ) ^ j * (q ^ 2) ^ Nat.choose j 2)) := by
      ring
    _ = (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) j *
          H433 a b q j * entry433BTail b q M j *
          Upstream.finiteQPoch
            (q * (q ^ 2) ^ (L - j)) (q ^ 2) j *
          Upstream.finiteQPoch
            (-a * (q ^ 2) ^ (L + j + 1))
            (q ^ 2) (M - j) *
          Upstream.finiteQPoch
            ((q ^ 2) ^ (M - j + 1)) (q ^ 2) j *
          entry433EulerTail q M j *
          Upstream.finiteQPoch
            ((-a * q) * (q ^ 2) ^ (M + j + 1))
            (q ^ 2) (M - j)) *
        (a ^ M * q ^ (2 * M) *
          ((-1 : ℂ) ^ j * q ^ (2 * j ^ 2))) := by
      rw [hscalar]
    _ = (a ^ M * q ^ (2 * M)) * entry433ClearedTerm a b q N M j := by
      unfold entry433ClearedTerm entry433EvenAlphaNumerator
      rw [hQsplit, hAsplit]
      ring

private theorem entry433SixTerm_specialize_even_scaled
    (a b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0)
    (M j : ℕ) (hj : j ≤ M) :
    (b ^ M * (q ^ 2) ^ (M * M)) *
        RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedTerm
          (-a * q) (a * q / b) (q / (q ^ 2) ^ M) (q ^ 2) M j =
      (a ^ M * q ^ (2 * M)) *
        entry433ClearedTerm a b q (2 * M) M j := by
  exact entry433SixTerm_specialize_scaled
    a b q hb hq M (2 * M) M j hj hj
    (entry433QTail_even_split q M j hj)
    (entry433ATail_even_split a q M j)

private theorem entry433SixTerm_specialize_odd_scaled
    (a b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0)
    (M j : ℕ) (hj : j ≤ M) :
    (b ^ M * (q ^ 2) ^ ((M + 1) * M)) *
        RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedTerm
          (-a * q) (a * q / b) (q / (q ^ 2) ^ (M + 1))
          (q ^ 2) M j =
      (a ^ M * q ^ (2 * M)) *
        entry433ClearedTerm a b q (2 * M + 1) M j := by
  apply entry433SixTerm_specialize_scaled
    a b q hb hq (M + 1) (2 * M + 1) M j hj (by omega)
  · simpa [show M + 1 - j = M + 1 - j by rfl] using
      entry433QTail_odd_split q M j hj
  · simpa [show M + 1 + j + 1 = M + j + 2 by omega] using
      entry433ATail_odd_split a q M j

private theorem entry433SixSum_specialize_even_scaled
    (a b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0) (M : ℕ) :
    (b ^ M * (q ^ 2) ^ (M * M)) *
        RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum
          (-a * q) (a * q / b) (q / (q ^ 2) ^ M) (q ^ 2) M =
      (a ^ M * q ^ (2 * M)) *
        entry433ClearedSum a b q (2 * M) M := by
  unfold RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum
    entry433ClearedSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hjmem
  have hj : j ≤ M := by
    have hjlt := Finset.mem_range.mp hjmem
    omega
  exact entry433SixTerm_specialize_even_scaled a b q hb hq M j hj

private theorem entry433SixSum_specialize_odd_scaled
    (a b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0) (M : ℕ) :
    (b ^ M * (q ^ 2) ^ ((M + 1) * M)) *
        RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum
          (-a * q) (a * q / b) (q / (q ^ 2) ^ (M + 1))
          (q ^ 2) M =
      (a ^ M * q ^ (2 * M)) *
        entry433ClearedSum a b q (2 * M + 1) M := by
  unfold RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum
    entry433ClearedSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hjmem
  have hj : j ≤ M := by
    have hjlt := Finset.mem_range.mp hjmem
    omega
  exact entry433SixTerm_specialize_odd_scaled a b q hb hq M j hj

private theorem entry433SixClosedProduct_specialize
    (a b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0)
    (L M : ℕ) :
    (b ^ M * (q ^ 2) ^ (L * M)) *
        RNotes.PartII.Chapter04.Entry_4_3_1.fixedBProduct
          (-a * q)
          ((a * q / b) * (q / (q ^ 2) ^ L)) (q ^ 2) M =
      (a ^ M * q ^ (2 * M)) *
        Upstream.finiteQPoch
          ((-b * q) * (q ^ 2) ^ L) (q ^ 2) M := by
  have hrL : (q ^ 2 : ℂ) ^ L ≠ 0 :=
    pow_ne_zero L (pow_ne_zero 2 hq)
  have hscale :
      (b * (q ^ 2) ^ L) ^ M =
        b ^ M * (q ^ 2) ^ (L * M) := by
    rw [mul_pow, ← pow_mul]
  have hfactor : ∀ k ∈ Finset.range M,
      (b * (q ^ 2) ^ L) *
          (((a * q / b) * (q / (q ^ 2) ^ L)) -
            (-a * q) * (q ^ 2) ^ (k + 1)) =
        (a * q ^ 2) *
          (1 - (((-b * q) * (q ^ 2) ^ L) * (q ^ 2) ^ k)) := by
    intro k _hk
    rw [pow_succ]
    field_simp [hb, hrL]
    ring
  unfold RNotes.PartII.Chapter04.Entry_4_3_1.fixedBProduct
  rw [← hscale, finiteQPoch_eq_prod_range]
  calc
    (b * (q ^ 2) ^ L) ^ M *
          (∏ k ∈ Finset.range M,
            (((a * q / b) * (q / (q ^ 2) ^ L)) -
              (-a * q) * (q ^ 2) ^ (k + 1))) =
        (∏ k ∈ Finset.range M, (b * (q ^ 2) ^ L)) *
          (∏ k ∈ Finset.range M,
            (((a * q / b) * (q / (q ^ 2) ^ L)) -
              (-a * q) * (q ^ 2) ^ (k + 1))) := by
      rw [Finset.prod_const, Finset.card_range]
    _ = ∏ k ∈ Finset.range M,
        ((b * (q ^ 2) ^ L) *
          (((a * q / b) * (q / (q ^ 2) ^ L)) -
            (-a * q) * (q ^ 2) ^ (k + 1))) := by
      exact Finset.prod_mul_distrib.symm
    _ = ∏ k ∈ Finset.range M,
        ((a * q ^ 2) *
          (1 - (((-b * q) * (q ^ 2) ^ L) * (q ^ 2) ^ k))) := by
      apply Finset.prod_congr rfl
      exact hfactor
    _ = (∏ k ∈ Finset.range M, (a * q ^ 2)) *
        ∏ k ∈ Finset.range M,
          (1 - (((-b * q) * (q ^ 2) ^ L) * (q ^ 2) ^ k)) := by
      exact Finset.prod_mul_distrib
    _ = (a * q ^ 2) ^ M *
        ∏ k ∈ Finset.range M,
          (1 - (((-b * q) * (q ^ 2) ^ L) * (q ^ 2) ^ k)) := by
      simp
    _ = (a ^ M * q ^ (2 * M)) *
        ∏ k ∈ Finset.range M,
          (1 - (((-b * q) * (q ^ 2) ^ L) * (q ^ 2) ^ k)) := by
      rw [mul_pow, (pow_mul q 2 M).symm]

/-! ### Closed cleared identities on the literal nonzero specialization -/

private theorem entry433Cleared_even_of_ne_zero
    (a b q : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (M : ℕ) :
    entry433ClearedSum a b q (2 * M) M =
      entry433ClearedTargetEven a b q M := by
  have hbridge := entry433SixSum_specialize_even_scaled a b q hb hq M
  have hclosed :=
    RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum_closed
      (-a * q) (a * q / b) (q / (q ^ 2) ^ M) (q ^ 2) M
  have hprod := entry433SixClosedProduct_specialize a b q hb hq M M
  have hAr : (-a * q) * (q ^ 2) = -a * q ^ 3 := by ring
  have hscaled :
      (a ^ M * q ^ (2 * M)) * entry433ClearedSum a b q (2 * M) M =
        (a ^ M * q ^ (2 * M)) * entry433ClearedTargetEven a b q M := by
    calc
      (a ^ M * q ^ (2 * M)) * entry433ClearedSum a b q (2 * M) M =
          (b ^ M * (q ^ 2) ^ (M * M)) *
            RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum
              (-a * q) (a * q / b) (q / (q ^ 2) ^ M) (q ^ 2) M :=
        hbridge.symm
      _ = (b ^ M * (q ^ 2) ^ (M * M)) *
          (RNotes.PartII.Chapter04.Entry_4_3_1.fixedBProduct
              (-a * q)
              ((a * q / b) * (q / (q ^ 2) ^ M)) (q ^ 2) M *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch ((-a * q) * (q ^ 2)) (q ^ 2) (2 * M)) := by
        rw [hclosed]
      _ = ((b ^ M * (q ^ 2) ^ (M * M)) *
            RNotes.PartII.Chapter04.Entry_4_3_1.fixedBProduct
              (-a * q)
              ((a * q / b) * (q / (q ^ 2) ^ M)) (q ^ 2) M) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch ((-a * q) * (q ^ 2)) (q ^ 2) (2 * M) := by
        ring
      _ = ((a ^ M * q ^ (2 * M)) *
            Upstream.finiteQPoch
              ((-b * q) * (q ^ 2) ^ M) (q ^ 2) M) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) (2 * M) := by
        rw [hprod, hAr]
      _ = (a ^ M * q ^ (2 * M)) * entry433ClearedTargetEven a b q M := by
        unfold entry433ClearedTargetEven
        ring
  have hscale : a ^ M * q ^ (2 * M) ≠ 0 :=
    mul_ne_zero (pow_ne_zero M ha) (pow_ne_zero (2 * M) hq)
  apply mul_left_cancel₀ hscale
  exact hscaled

private theorem entry433Cleared_odd_of_ne_zero
    (a b q : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (M : ℕ) :
    entry433ClearedSum a b q (2 * M + 1) M =
      entry433ClearedTargetOdd a b q M := by
  have hbridge := entry433SixSum_specialize_odd_scaled a b q hb hq M
  have hclosed :=
    RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum_closed
      (-a * q) (a * q / b) (q / (q ^ 2) ^ (M + 1)) (q ^ 2) M
  have hprod := entry433SixClosedProduct_specialize a b q hb hq (M + 1) M
  have hAr : (-a * q) * (q ^ 2) = -a * q ^ 3 := by ring
  have hscaled :
      (a ^ M * q ^ (2 * M)) * entry433ClearedSum a b q (2 * M + 1) M =
        (a ^ M * q ^ (2 * M)) * entry433ClearedTargetOdd a b q M := by
    calc
      (a ^ M * q ^ (2 * M)) * entry433ClearedSum a b q (2 * M + 1) M =
          (b ^ M * (q ^ 2) ^ ((M + 1) * M)) *
            RNotes.PartII.Chapter04.Entry_4_3_1.sixClearedSum
              (-a * q) (a * q / b) (q / (q ^ 2) ^ (M + 1))
              (q ^ 2) M := hbridge.symm
      _ = (b ^ M * (q ^ 2) ^ ((M + 1) * M)) *
          (RNotes.PartII.Chapter04.Entry_4_3_1.fixedBProduct
              (-a * q)
              ((a * q / b) * (q / (q ^ 2) ^ (M + 1))) (q ^ 2) M *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch ((-a * q) * (q ^ 2)) (q ^ 2) (2 * M)) := by
        rw [hclosed]
      _ = ((b ^ M * (q ^ 2) ^ ((M + 1) * M)) *
            RNotes.PartII.Chapter04.Entry_4_3_1.fixedBProduct
              (-a * q)
              ((a * q / b) * (q / (q ^ 2) ^ (M + 1))) (q ^ 2) M) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch ((-a * q) * (q ^ 2)) (q ^ 2) (2 * M) := by
        ring
      _ = ((a ^ M * q ^ (2 * M)) *
            Upstream.finiteQPoch
              ((-b * q) * (q ^ 2) ^ (M + 1)) (q ^ 2) M) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) (2 * M) := by
        rw [hprod, hAr]
      _ = (a ^ M * q ^ (2 * M)) * entry433ClearedTargetOdd a b q M := by
        unfold entry433ClearedTargetOdd
        ring
  have hscale : a ^ M * q ^ (2 * M) ≠ 0 :=
    mul_ne_zero (pow_ne_zero M ha) (pow_ne_zero (2 * M) hq)
  apply mul_left_cancel₀ hscale
  exact hscaled

/-! ### q=0 and b=0 polynomial branches -/

@[simp] private theorem entry433_finiteQPoch_zero_parameter
    (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch 0 q n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih]
      simp

@[simp] private theorem entry433_qPochhammer_zero_base
    (n : ℕ) :
    RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [RNotesQseries.qPochhammer_succ, ih]
      norm_num

private theorem entry433ClearedTerm_q_zero_zero
    (a b : ℂ) (N M : ℕ) :
    entry433ClearedTerm a b 0 N M 0 = 1 := by
  simp [entry433ClearedTerm, entry433EvenAlphaNumerator,
    entry433EulerTail, entry433BTail, entry433QTail, entry433ATail,
    H433,
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]

private theorem entry433ClearedTerm_q_zero_of_ne_zero
    (a b : ℂ) (N M j : ℕ) (hj : j ≠ 0) :
    entry433ClearedTerm a b 0 N M j = 0 := by
  have hexp : 2 * j ^ 2 ≠ 0 := by
    positivity
  have hnum : entry433EvenAlphaNumerator a b 0 j = 0 := by
    unfold entry433EvenAlphaNumerator
    rw [zero_pow hexp]
    ring
  unfold entry433ClearedTerm
  rw [hnum]
  ring

@[simp] private theorem entry433ClearedSum_q_zero
    (a b : ℂ) (N M : ℕ) :
    entry433ClearedSum a b 0 N M = 1 := by
  unfold entry433ClearedSum
  rw [Finset.sum_eq_single 0]
  · exact entry433ClearedTerm_q_zero_zero a b N M
  · intro j _hj hj0
    exact entry433ClearedTerm_q_zero_of_ne_zero a b N M j hj0
  · simp

@[simp] private theorem entry433ClearedTargetEven_q_zero
    (a b : ℂ) (M : ℕ) :
    entry433ClearedTargetEven a b 0 M = 1 := by
  simp [entry433ClearedTargetEven]

@[simp] private theorem entry433ClearedTargetOdd_q_zero
    (a b : ℂ) (M : ℕ) :
    entry433ClearedTargetOdd a b 0 M = 1 := by
  simp [entry433ClearedTargetOdd]

private theorem entry433EvenAlphaNumerator_b_zero
    (a q : ℂ) (j : ℕ) :
    entry433EvenAlphaNumerator a 0 q j =
      RNotes.PartII.Chapter04.Entry_4_3_1.entry431EvenAlphaNumerator
        (-a) q j := by
  unfold entry433EvenAlphaNumerator
    RNotes.PartII.Chapter04.Entry_4_3_1.entry431EvenAlphaNumerator
  rw [H433_zero_b]
  have hqpow :
      q ^ (j ^ 2) * q ^ (2 * j ^ 2) = q ^ (3 * j ^ 2) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (-1 : ℂ) ^ j *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) j *
          ((-a) ^ j * q ^ (j ^ 2)) * q ^ (2 * j ^ 2) =
        (-1 : ℂ) ^ j *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) j *
          (-a) ^ j * (q ^ (j ^ 2) * q ^ (2 * j ^ 2)) := by
      ring
    _ = (-1 : ℂ) ^ j *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) j *
          (-a) ^ j * q ^ (3 * j ^ 2) := by
      rw [hqpow]

private theorem entry433ClearedTerm_b_zero
    (a q : ℂ) (N M j : ℕ) :
    entry433ClearedTerm a 0 q N M j =
      RNotes.PartII.Chapter04.Entry_4_3_1.clearedBaileyTerm
        (-a) q N M j := by
  have hnum := entry433EvenAlphaNumerator_b_zero a q j
  unfold entry433ClearedTerm
    RNotes.PartII.Chapter04.Entry_4_3_1.clearedBaileyTerm
    entry433EulerTail entry433BTail entry433QTail entry433ATail
    RNotes.PartII.Chapter04.Entry_4_3_1.alphaEulerTail
    RNotes.PartII.Chapter04.Entry_4_3_1.baileyQTail
    RNotes.PartII.Chapter04.Entry_4_3_1.baileyATail
  rw [hnum]
  simp

private theorem entry433ClearedSum_b_zero
    (a q : ℂ) (N M : ℕ) :
    entry433ClearedSum a 0 q N M =
      RNotes.PartII.Chapter04.Entry_4_3_1.clearedBaileySum
        (-a) q N M := by
  unfold entry433ClearedSum
    RNotes.PartII.Chapter04.Entry_4_3_1.clearedBaileySum
  apply Finset.sum_congr rfl
  intro j _hj
  exact entry433ClearedTerm_b_zero a q N M j

private theorem entry433Cleared_even_b_zero
    (a q : ℂ) (M : ℕ) :
    entry433ClearedSum a 0 q (2 * M) M =
      entry433ClearedTargetEven a 0 q M := by
  rw [entry433ClearedSum_b_zero]
  rw [RNotes.PartII.Chapter04.Entry_4_3_1.clearedBailey_even]
  unfold entry433ClearedTargetEven
  simp

private theorem entry433Cleared_odd_b_zero
    (a q : ℂ) (M : ℕ) :
    entry433ClearedSum a 0 q (2 * M + 1) M =
      entry433ClearedTargetOdd a 0 q M := by
  rw [entry433ClearedSum_b_zero]
  rw [RNotes.PartII.Chapter04.Entry_4_3_1.clearedBailey_odd]
  unfold entry433ClearedTargetOdd
  simp

private theorem entry433Cleared_even_of_a_ne_zero
    (a b q : ℂ) (ha : a ≠ 0) (M : ℕ) :
    entry433ClearedSum a b q (2 * M) M =
      entry433ClearedTargetEven a b q M := by
  by_cases hq : q = 0
  · subst q
    simp
  by_cases hb : b = 0
  · subst b
    exact entry433Cleared_even_b_zero a q M
  exact entry433Cleared_even_of_ne_zero a b q ha hb hq M

private theorem entry433Cleared_odd_of_a_ne_zero
    (a b q : ℂ) (ha : a ≠ 0) (M : ℕ) :
    entry433ClearedSum a b q (2 * M + 1) M =
      entry433ClearedTargetOdd a b q M := by
  by_cases hq : q = 0
  · subst q
    simp
  by_cases hb : b = 0
  · subst b
    exact entry433Cleared_odd_b_zero a q M
  exact entry433Cleared_odd_of_ne_zero a b q ha hb hq M

/-! ### Removing the artificial a≠0 specialization hypothesis -/

@[fun_prop] private theorem continuous_finiteQPoch_parameter433
    (q : ℂ) (n : ℕ) :
    Continuous (fun x : ℂ => Upstream.finiteQPoch x q n) := by
  induction n with
  | zero =>
      simpa using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ n ih =>
      rw [show
        (fun x : ℂ => Upstream.finiteQPoch x q (n + 1)) =
          fun x : ℂ => Upstream.finiteQPoch x q n * (1 - x * q ^ n) by
            funext x
            rw [Upstream.finiteQPoch_succ]]
      exact ih.mul (by fun_prop)

@[fun_prop] private theorem continuous_H433_a
    (b q : ℂ) (n : ℕ) :
    Continuous (fun a : ℂ => H433 a b q n) := by
  induction n with
  | zero =>
      simpa [H433] using
        (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ n ih =>
      rw [show
        (fun a : ℂ => H433 a b q (n + 1)) =
          fun a : ℂ => H433 a b q n *
            (b - a * q ^ (2 * n + 1)) by
              funext a
              rw [H433_succ]]
      exact ih.mul (by fun_prop)

@[fun_prop] private theorem continuous_entry433ClearedTerm_a
    (b q : ℂ) (N M j : ℕ) :
    Continuous (fun a : ℂ => entry433ClearedTerm a b q N M j) := by
  unfold entry433ClearedTerm entry433EvenAlphaNumerator
    entry433EulerTail entry433BTail entry433QTail entry433ATail
  fun_prop

@[fun_prop] private theorem continuous_entry433ClearedSum_a
    (b q : ℂ) (N M : ℕ) :
    Continuous (fun a : ℂ => entry433ClearedSum a b q N M) := by
  unfold entry433ClearedSum
  fun_prop

@[fun_prop] private theorem continuous_entry433ClearedTargetEven_a
    (b q : ℂ) (M : ℕ) :
    Continuous (fun a : ℂ => entry433ClearedTargetEven a b q M) := by
  unfold entry433ClearedTargetEven
  fun_prop

@[fun_prop] private theorem continuous_entry433ClearedTargetOdd_a
    (b q : ℂ) (M : ℕ) :
    Continuous (fun a : ℂ => entry433ClearedTargetOdd a b q M) := by
  unfold entry433ClearedTargetOdd
  fun_prop

/-- Unconditional polynomial terminating 6phi5 specialization, even outer
index. No parameter is assumed nonzero. -/
theorem entry433Cleared_even
    (a b q : ℂ) (M : ℕ) :
    entry433ClearedSum a b q (2 * M) M =
      entry433ClearedTargetEven a b q M := by
  let s : Set ℂ := ({0} : Set ℂ)ᶜ
  let lhs : ℂ → ℂ := fun x => entry433ClearedSum x b q (2 * M) M
  let rhs : ℂ → ℂ := fun x => entry433ClearedTargetEven x b q M
  have hs : Dense s := by
    dsimp [s]
    exact dense_compl_singleton (0 : ℂ)
  have hd : DenseRange (fun x : s => (x : ℂ)) := hs.denseRange_val
  have hlhs : Continuous lhs := by
    dsimp [lhs]
    fun_prop
  have hrhs : Continuous rhs := by
    dsimp [rhs]
    fun_prop
  have heq : lhs = rhs := by
    apply hd.equalizer hlhs hrhs
    funext x
    dsimp [lhs, rhs]
    apply entry433Cleared_even_of_a_ne_zero (x : ℂ) b q
    have hx := x.property
    change (x : ℂ) ≠ 0 at hx
    exact hx
  exact congrFun heq a

/-- Unconditional polynomial terminating 6phi5 specialization, odd outer
index. No parameter is assumed nonzero. -/
theorem entry433Cleared_odd
    (a b q : ℂ) (M : ℕ) :
    entry433ClearedSum a b q (2 * M + 1) M =
      entry433ClearedTargetOdd a b q M := by
  let s : Set ℂ := ({0} : Set ℂ)ᶜ
  let lhs : ℂ → ℂ := fun x => entry433ClearedSum x b q (2 * M + 1) M
  let rhs : ℂ → ℂ := fun x => entry433ClearedTargetOdd x b q M
  have hs : Dense s := by
    dsimp [s]
    exact dense_compl_singleton (0 : ℂ)
  have hd : DenseRange (fun x : s => (x : ℂ)) := hs.denseRange_val
  have hlhs : Continuous lhs := by
    dsimp [lhs]
    fun_prop
  have hrhs : Continuous rhs := by
    dsimp [rhs]
    fun_prop
  have heq : lhs = rhs := by
    apply hd.equalizer hlhs hrhs
    funext x
    dsimp [lhs, rhs]
    apply entry433Cleared_odd_of_a_ne_zero (x : ℂ) b q
    have hx := x.property
    change (x : ℂ) ≠ 0 at hx
    exact hx
  exact congrFun heq a

/-! ## Reduced-beta clearing -/

private theorem entry433Beta_clear_even
    (a b q : ℂ) (M : ℕ) :
    entry433CommonDenominator a b q (2 * M) M *
        reducedBNumerator b q (2 * M) =
      (Upstream.finiteQPoch q q (2 * M) *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) (2 * M) *
          reducedBDenominator b q (2 * M)) *
        entry433ClearedTargetEven a b q M := by
  have hA :
      Upstream.finiteQPoch (-a * q ^ 2) q (2 * M + 2 * M) =
        Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) (2 * M) *
          Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) (2 * M) := by
    have h := finiteQPoch_even_odd (-a * q ^ 2) q (2 * M)
    have hlen : 2 * (2 * M) = 2 * M + 2 * M := by omega
    have hshift : (-a * q ^ 2) * q = -a * q ^ 3 := by ring
    rw [hlen, hshift] at h
    exact h
  have hBstart :
      -b * q ^ (2 * M + 1) = (-b * q) * (q ^ 2) ^ M := by
    rw [show 2 * M + 1 = 1 + 2 * M by omega,
      pow_add, pow_one, (pow_mul q 2 M).symm]
    ring
  unfold entry433CommonDenominator entry433ClearedTargetEven
  rw [reducedBNumerator_even, reducedBDenominator_even,
    hA, hBstart]
  ring

private theorem entry433Beta_clear_odd
    (a b q : ℂ) (M : ℕ) :
    entry433CommonDenominator a b q (2 * M + 1) M *
        reducedBNumerator b q (2 * M + 1) =
      (Upstream.finiteQPoch q q (2 * M + 1) *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) (2 * M + 1) *
          reducedBDenominator b q (2 * M + 1)) *
        entry433ClearedTargetOdd a b q M := by
  have hA :
      Upstream.finiteQPoch (-a * q ^ 2) q
          ((2 * M + 1) + 2 * M) =
        Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) (2 * M + 1) *
          Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) (2 * M) := by
    have h := finiteQPoch_even_odd_succ433 (-a * q ^ 2) q (2 * M)
    have hlen : 2 * (2 * M) + 1 = (2 * M + 1) + 2 * M := by omega
    have hshift : (-a * q ^ 2) * q = -a * q ^ 3 := by ring
    rw [hlen, hshift] at h
    exact h
  have hBstart :
      -b * q ^ (2 * M + 3) =
        (-b * q) * (q ^ 2) ^ (M + 1) := by
    rw [show 2 * M + 3 = 1 + 2 * (M + 1) by omega,
      pow_add, pow_one, (pow_mul q 2 (M + 1)).symm]
    ring
  unfold entry433CommonDenominator entry433ClearedTargetOdd
  rw [reducedBNumerator_odd, reducedBDenominator_odd,
    hA, hBstart]
  ring

/-! ## Nonvanishing consequences needed only to divide back -/

private theorem entry433EulerEven_ne_zero_of_baseQ
    (q : ℂ)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 := by
  have h := hQ (2 * n)
  rw [finiteQPoch_even_odd] at h
  have h2 := (mul_ne_zero_iff.mp h).2
  have hshift : q * q = q ^ 2 := by ring
  simpa [hshift] using h2

private theorem entry433AEven_ne_zero_of_baseQ
    (a q : ℂ)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (n : ℕ) :
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0 := by
  have h := hA (2 * n)
  rw [finiteQPoch_even_odd] at h
  exact (mul_ne_zero_iff.mp h).1

private theorem entry433ReducedBDenominator_ne_zero
    (b q : ℂ) (hB : BEvenAdmissible b q) (n : ℕ) :
    reducedBDenominator b q n ≠ 0 := by
  unfold reducedBDenominator
  exact hB (n / 2)

private theorem entry433CommonDenominator_ne_zero
    (a b q : ℂ) (N M : ℕ)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hB : BEvenAdmissible b q) :
    entry433CommonDenominator a b q N M ≠ 0 := by
  unfold entry433CommonDenominator
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (hQ N) (hA (N + 2 * M)))
      (entry433EulerEven_ne_zero_of_baseQ q hQ M))
    (hB M)

private theorem entry433BaileyTerm_eq_cleared_div
    (a b q : ℂ) (N M j : ℕ)
    (hNM : 2 * M ≤ N) (hj : j ≤ M)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hB : BEvenAdmissible b q) :
    entry433EvenAlpha a b q j /
        (Upstream.finiteQPoch q q (N - 2 * j) *
          Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * j)) =
      entry433ClearedTerm a b q N M j /
        entry433CommonDenominator a b q N M := by
  have hRj := entry433EulerEven_ne_zero_of_baseQ q hQ j
  have hBj :
      Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) j ≠ 0 := hB j
  have hQj := hQ (N - 2 * j)
  have hAj := hA (N + 2 * j)
  have hleft :
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
          Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) j) *
        (Upstream.finiteQPoch q q (N - 2 * j) *
          Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hRj hBj) (mul_ne_zero hQj hAj)
  have hcommon := entry433CommonDenominator_ne_zero
    a b q N M hQ hA hB
  calc
    entry433EvenAlpha a b q j /
          (Upstream.finiteQPoch q q (N - 2 * j) *
            Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * j)) =
        entry433EvenAlphaNumerator a b q j /
          ((Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
              Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) j) *
            (Upstream.finiteQPoch q q (N - 2 * j) *
              Upstream.finiteQPoch (-a * q ^ 2) q (N + 2 * j))) := by
      rw [entry433EvenAlpha_eq_numerator]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = entry433ClearedTerm a b q N M j /
        entry433CommonDenominator a b q N M := by
      apply (div_eq_div_iff hleft hcommon).2
      have hcert := entry433ClearedTerm_certificate a b q N M j hNM hj
      simpa [mul_comm, mul_left_comm, mul_assoc] using hcert

private theorem entry433TargetEven_div_common_eq_beta
    (a b q : ℂ) (M : ℕ)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hB : BEvenAdmissible b q) :
    entry433ClearedTargetEven a b q M /
        entry433CommonDenominator a b q (2 * M) M =
      entry433Beta a b q (2 * M) := by
  have hcommon := entry433CommonDenominator_ne_zero
    a b q (2 * M) M hQ hA hB
  have hbetaA := entry433AEven_ne_zero_of_baseQ a q hA (2 * M)
  have hbetaB := entry433ReducedBDenominator_ne_zero b q hB (2 * M)
  have hbetaDen :
      Upstream.finiteQPoch q q (2 * M) *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) (2 * M) *
          reducedBDenominator b q (2 * M) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hQ (2 * M)) hbetaA) hbetaB
  unfold entry433Beta
  apply (div_eq_div_iff hcommon hbetaDen).2
  have hclear := entry433Beta_clear_even a b q M
  simpa [mul_comm, mul_left_comm, mul_assoc] using hclear.symm

private theorem entry433TargetOdd_div_common_eq_beta
    (a b q : ℂ) (M : ℕ)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hB : BEvenAdmissible b q) :
    entry433ClearedTargetOdd a b q M /
        entry433CommonDenominator a b q (2 * M + 1) M =
      entry433Beta a b q (2 * M + 1) := by
  have hcommon := entry433CommonDenominator_ne_zero
    a b q (2 * M + 1) M hQ hA hB
  have hbetaA := entry433AEven_ne_zero_of_baseQ a q hA (2 * M + 1)
  have hbetaB := entry433ReducedBDenominator_ne_zero b q hB (2 * M + 1)
  have hbetaDen :
      Upstream.finiteQPoch q q (2 * M + 1) *
          Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) (2 * M + 1) *
          reducedBDenominator b q (2 * M + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hQ (2 * M + 1)) hbetaA) hbetaB
  unfold entry433Beta
  apply (div_eq_div_iff hcommon hbetaDen).2
  have hclear := entry433Beta_clear_odd a b q M
  simpa [mul_comm, mul_left_comm, mul_assoc] using hclear.symm

/-! ## Parity collapse of the Bailey sum -/

private theorem sum_range_even_only433
    (F : ℕ → ℂ) (hodd : ∀ j : ℕ, F (2 * j + 1) = 0) :
    ∀ M : ℕ,
      (∑ k ∈ Finset.range (2 * M + 1), F k) =
        ∑ j ∈ Finset.range (M + 1), F (2 * j) := by
  intro M
  induction M with
  | zero =>
      simp
  | succ M ih =>
      have hlen :
          2 * (M + 1) + 1 = (2 * M + 1) + 2 := by
        omega
      have htail :
          (∑ t ∈ Finset.range 2, F ((2 * M + 1) + t)) =
            F (2 * (M + 1)) := by
        calc
          (∑ t ∈ Finset.range 2, F ((2 * M + 1) + t)) =
              F (2 * M + 1) + F ((2 * M + 1) + 1) := by
            norm_num [Finset.sum_range_succ]
          _ = F ((2 * M + 1) + 1) := by
            rw [hodd M, zero_add]
          _ = F (2 * (M + 1)) := by
            congr 1
      calc
        (∑ k ∈ Finset.range (2 * (M + 1) + 1), F k) =
            (∑ k ∈ Finset.range (2 * M + 1), F k) +
              ∑ t ∈ Finset.range 2, F ((2 * M + 1) + t) := by
          rw [hlen]
          exact Finset.sum_range_add F (2 * M + 1) 2
        _ = (∑ j ∈ Finset.range (M + 1), F (2 * j)) +
              F (2 * (M + 1)) := by
          rw [ih, htail]
        _ = ∑ j ∈ Finset.range ((M + 1) + 1), F (2 * j) := by
          simpa using
            (Finset.sum_range_succ
              (fun j : ℕ => F (2 * j)) (M + 1)).symm

private theorem sum_range_odd_only433
    (F : ℕ → ℂ) (hodd : ∀ j : ℕ, F (2 * j + 1) = 0)
    (M : ℕ) :
    (∑ k ∈ Finset.range (2 * M + 2), F k) =
      ∑ j ∈ Finset.range (M + 1), F (2 * j) := by
  calc
    (∑ k ∈ Finset.range (2 * M + 2), F k) =
        (∑ k ∈ Finset.range (2 * M + 1), F k) + F (2 * M + 1) := by
      rw [show 2 * M + 2 = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ]
    _ = ∑ j ∈ Finset.range (M + 1), F (2 * j) := by
      rw [sum_range_even_only433 F hodd M, hodd M]
      ring

private theorem entry433_bailey_relation_even
    (a b q : ℂ) (M : ℕ)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hB : BEvenAdmissible b q) :
    (∑ k ∈ Finset.range (2 * M + 1),
      entry433Alpha a b q k /
        (Upstream.finiteQPoch q q (2 * M - k) *
          Upstream.finiteQPoch (-a * q ^ 2) q (2 * M + k))) =
      entry433Beta a b q (2 * M) := by
  let F : ℕ → ℂ := fun k =>
    entry433Alpha a b q k /
      (Upstream.finiteQPoch q q (2 * M - k) *
        Upstream.finiteQPoch (-a * q ^ 2) q (2 * M + k))
  have hodd : ∀ j : ℕ, F (2 * j + 1) = 0 := by
    intro j
    simp [F]
  rw [show
    (∑ k ∈ Finset.range (2 * M + 1),
      entry433Alpha a b q k /
        (Upstream.finiteQPoch q q (2 * M - k) *
          Upstream.finiteQPoch (-a * q ^ 2) q (2 * M + k))) =
      ∑ k ∈ Finset.range (2 * M + 1), F k by rfl,
    sum_range_even_only433 F hodd M]
  calc
    (∑ j ∈ Finset.range (M + 1), F (2 * j)) =
        ∑ j ∈ Finset.range (M + 1),
          entry433ClearedTerm a b q (2 * M) M j /
            entry433CommonDenominator a b q (2 * M) M := by
      apply Finset.sum_congr rfl
      intro j hjmem
      have hj : j ≤ M := by
        have hjlt := Finset.mem_range.mp hjmem
        omega
      dsimp [F]
      rw [entry433Alpha_even]
      exact entry433BaileyTerm_eq_cleared_div
        a b q (2 * M) M j (by omega) hj hQ hA hB
    _ = entry433ClearedSum a b q (2 * M) M /
        entry433CommonDenominator a b q (2 * M) M := by
      unfold entry433ClearedSum
      rw [Finset.sum_div]
    _ = entry433ClearedTargetEven a b q M /
        entry433CommonDenominator a b q (2 * M) M := by
      rw [entry433Cleared_even]
    _ = entry433Beta a b q (2 * M) :=
      entry433TargetEven_div_common_eq_beta a b q M hQ hA hB

private theorem entry433_bailey_relation_odd
    (a b q : ℂ) (M : ℕ)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hB : BEvenAdmissible b q) :
    (∑ k ∈ Finset.range (2 * M + 2),
      entry433Alpha a b q k /
        (Upstream.finiteQPoch q q (2 * M + 1 - k) *
          Upstream.finiteQPoch (-a * q ^ 2) q (2 * M + 1 + k))) =
      entry433Beta a b q (2 * M + 1) := by
  let F : ℕ → ℂ := fun k =>
    entry433Alpha a b q k /
      (Upstream.finiteQPoch q q (2 * M + 1 - k) *
        Upstream.finiteQPoch (-a * q ^ 2) q (2 * M + 1 + k))
  have hodd : ∀ j : ℕ, F (2 * j + 1) = 0 := by
    intro j
    simp [F]
  rw [show
    (∑ k ∈ Finset.range (2 * M + 2),
      entry433Alpha a b q k /
        (Upstream.finiteQPoch q q (2 * M + 1 - k) *
          Upstream.finiteQPoch (-a * q ^ 2) q (2 * M + 1 + k))) =
      ∑ k ∈ Finset.range (2 * M + 2), F k by rfl,
    sum_range_odd_only433 F hodd M]
  calc
    (∑ j ∈ Finset.range (M + 1), F (2 * j)) =
        ∑ j ∈ Finset.range (M + 1),
          entry433ClearedTerm a b q (2 * M + 1) M j /
            entry433CommonDenominator a b q (2 * M + 1) M := by
      apply Finset.sum_congr rfl
      intro j hjmem
      have hj : j ≤ M := by
        have hjlt := Finset.mem_range.mp hjmem
        omega
      dsimp [F]
      rw [entry433Alpha_even]
      exact entry433BaileyTerm_eq_cleared_div
        a b q (2 * M + 1) M j (by omega) hj hQ hA hB
    _ = entry433ClearedSum a b q (2 * M + 1) M /
        entry433CommonDenominator a b q (2 * M + 1) M := by
      unfold entry433ClearedSum
      rw [Finset.sum_div]
    _ = entry433ClearedTargetOdd a b q M /
        entry433CommonDenominator a b q (2 * M + 1) M := by
      rw [entry433Cleared_odd]
    _ = entry433Beta a b q (2 * M + 1) :=
      entry433TargetOdd_div_common_eq_beta a b q M hQ hA hB

/-- Finite Bailey relation for the reduced `entry433Beta` on the temporary
regular locus. `BRawAdmissible` and `b ≠ 0` are deliberately absent: the
reduced beta only divides by the even base-q² b-prefix. -/
theorem entry433_bailey_relation
    (a b q : ℂ) (N : ℕ)
    (hQ : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hB : BEvenAdmissible b q) :
    (∑ k ∈ Finset.range (N + 1),
      entry433Alpha a b q k /
        (Upstream.finiteQPoch q q (N - k) *
          Upstream.finiteQPoch (-a * q ^ 2) q (N + k))) =
      entry433Beta a b q N := by
  rcases Nat.even_or_odd' N with ⟨M, h | h⟩
  · rw [h]
    exact entry433_bailey_relation_even a b q M hQ hA hB
  · rw [h]
    exact entry433_bailey_relation_odd a b q M hQ hA hB

end

end RNotes.PartII.Chapter04.Entry_4_3_3


