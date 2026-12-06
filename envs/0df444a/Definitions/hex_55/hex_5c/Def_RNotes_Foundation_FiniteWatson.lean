-- Prove2me | Definitions.hex_55.hex_5c.Def_RNotes_Foundation_FiniteWatson
-- name    : RNotes_Foundation_FiniteWatson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:44:05.123485+00:00
-- url     : https://prove2.me/theorems/555cbea5-bbd7-5e7d-a71f-0a41e61d7eab
-- title:
--   Lost Notebook formalization support module Foundation.FiniteWatson
-- statement:
--   Support module `RNotes.Foundation.FiniteWatson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.FiniteWatson of the rnote repository at 10f18208.

import Definitions.hex_38.hex_0d.Def_RNotes_Foundation_BaileyUnitPair
import Definitions.hex_91.hex_a5.Def_RNotes_Foundation_FiniteBaileyTransform
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Two finite Bailey steps toward Watson's transformation

The classical unit pair proved by an elementary q-Gosper telescope has delta
beta.  Applying the finite Bailey transform with parameters `b,c` therefore
collapses the beta-side sum to its zeroth term.  The resulting pair is the
terminating `6phi5` seed traditionally used in Watson's terminating `8phi7`
transformation.  A second transform with parameters `d,e` supplies Watson's
finite identity.

This file first records the seed pair without expanding the transformed
alpha.  That form keeps the two applications of Bailey's lemma structurally
visible; later term bridges can unfold it into the conventional
very-well-poised hypergeometric notation.
-/

namespace RNotes.Foundation.FiniteWatson

open RNotes
open RNotes.Foundation.BaileyUnitPair
open RNotes.Foundation.FiniteBaileyTransform

/-! ## The terminating `6phi5` seed -/

/-- The alpha sequence obtained by applying the finite Bailey transform with
parameters `b,c` to the classical unit alpha.  Expanding the two definitions
gives the standard very-well-poised `6phi5` coefficient. -/
noncomputable def watsonSeedAlpha (a q b c : ℂ) (n : ℕ) : ℂ :=
  Upstream.Bailey.TransformAlpha a q b c (classicalUnitAlpha a q) n

/-- The beta sequence of the transformed unit pair.  Because the original
beta is a delta sequence, only the zeroth transform coefficient survives,
leaving this single quotient of four finite q-Pochhammer products. -/
noncomputable def watsonSeedBeta (a q b c : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q / (b * c)) q n /
    (Upstream.finiteQPoch (a * q / b) q n *
      Upstream.finiteQPoch (a * q / c) q n *
      Upstream.finiteQPochhammer q n)

/-- The beta transform of the delta sequence collapses exactly to
`watsonSeedBeta`.  This finite-sum collapse is the formal terminating
`6phi5` evaluation once paired with the transformed alpha. -/
theorem transformBeta_unit_eq_watsonSeedBeta
    (a q b c : ℂ) (n : ℕ) :
    Upstream.Bailey.TransformBeta a q b c classicalUnitBeta n =
      watsonSeedBeta a q b c n := by
  change RNotesQseries.PartII.Ch09.BaileyTransformBeta
      a q b c classicalUnitBeta n = _
  rw [RNotesQseries.PartII.Ch09.BaileyTransformBeta_eq_sum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp [RNotesQseries.PartII.Ch09.baileyTransformCoeff,
      classicalUnitBeta, watsonSeedBeta]
  · intro k hk hk0
    simp [classicalUnitBeta, hk0]
  · simp

/-- The first finite Bailey step turns the elementary unit pair into the
terminating `6phi5` seed pair through level `N`.  Its mathematical input is
only the q-Gosper unit-pair proof and the audited generic Bailey kernel. -/
theorem watsonSeedPairUpTo (a q b c : ℂ) (N : ℕ)
    (hunit : UnitPairRegular a q N)
    (htransform : TransformRegular a q b c N) :
    Upstream.Bailey.IsPairUpTo a q (watsonSeedAlpha a q b c)
      (watsonSeedBeta a q b c) N := by
  have hpair := transformPairUpTo a q b c
    (classicalUnitAlpha a q) classicalUnitBeta N
    (classicalUnitPair_upTo a q N hunit) htransform
  intro n hn
  rw [← transformBeta_unit_eq_watsonSeedBeta a q b c n]
  exact hpair n hn

/-! ## The second Bailey step -/

/-- The alpha sequence after the second finite Bailey transform, now with
parameters `d,e`.  Expanding both transform layers and the unit alpha gives
the terminating very-well-poised `8phi7` summand in Watson's theorem. -/
noncomputable def watsonAlpha (a q b c d e : ℂ) (n : ℕ) : ℂ :=
  Upstream.Bailey.TransformAlpha a q d e (watsonSeedAlpha a q b c) n

/-- The beta sequence after the second transform.  Expanding the outer
finite sum and `watsonSeedBeta` gives the terminating balanced `4phi3` side,
including Watson's finite product prefactor. -/
noncomputable def watsonBeta (a q b c d e : ℂ) (n : ℕ) : ℂ :=
  Upstream.Bailey.TransformBeta a q d e (watsonSeedBeta a q b c) n

/-- Two audited finite Bailey steps, beginning with the elementary unit-pair
telescope, produce Watson's transformed Bailey pair through level `N`.
This theorem is the structural form of the terminating `8phi7`-to-`4phi3`
transformation before conventional hypergeometric term normalization. -/
theorem watsonPairUpTo (a q b c d e : ℂ) (N : ℕ)
    (hunit : UnitPairRegular a q N)
    (hbc : TransformRegular a q b c N)
    (hde : TransformRegular a q d e N) :
    Upstream.Bailey.IsPairUpTo a q (watsonAlpha a q b c d e)
      (watsonBeta a q b c d e) N := by
  exact transformPairUpTo a q d e
    (watsonSeedAlpha a q b c) (watsonSeedBeta a q b c) N
    (watsonSeedPairUpTo a q b c N hunit hbc) hde

/-- The level-`N` equality supplied by the two-step pair construction.  Its
left side is Watson's terminating `4phi3` expression and its right side is
the terminating `8phi7` Bailey sum once the named definitions are expanded.
Separate algebraic bridge lemmas will put both sides into the source's
standard parameter order without changing this proof. -/
theorem finiteWatsonBaileyIdentity (a q b c d e : ℂ) (N : ℕ)
    (hunit : UnitPairRegular a q N)
    (hbc : TransformRegular a q b c N)
    (hde : TransformRegular a q d e N) :
    watsonBeta a q b c d e N =
      Upstream.Bailey.Beta a q (watsonAlpha a q b c d e) N :=
  watsonPairUpTo a q b c d e N hunit hbc hde N le_rfl

/-! ## Explicit finite-sum form

The structural pair equality is now expanded one layer further.  The left
summand is the outer Bailey coefficient multiplied by the collapsed `6phi5`
seed; the right summand is the twice-transformed unit alpha divided by the
Bailey kernel at level `N`.  Thus the theorem below is already a literal
finite-product identity.  Subsequent normalization only changes each
summand into the conventional `q^-N` notation used for Watson's terminating
`8phi7`-to-`4phi3` transformation.
-/

/-- The finite `4phi3`-side summand before extracting Watson's product
prefactor.  Every factor is an ordinary finite q-Pochhammer product, so this
form remains meaningful without square-root choices or infinite products. -/
noncomputable def watsonFourPhiSummand
    (a q b c d e : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch d q k * Upstream.finiteQPoch e q k *
        (a * q / (d * e)) ^ k *
        Upstream.finiteQPoch (a * q / (d * e)) q (N - k)) /
      (Upstream.finiteQPoch (a * q / d) q N *
        Upstream.finiteQPoch (a * q / e) q N *
        Upstream.finiteQPochhammer q (N - k)) *
    (Upstream.finiteQPoch (a * q / (b * c)) q k /
      (Upstream.finiteQPoch (a * q / b) q k *
        Upstream.finiteQPoch (a * q / c) q k *
        Upstream.finiteQPochhammer q k))

/-- The finite very-well-poised `8phi7`-side summand before the terminating
factor `(q^-N;q)_k` is exposed.  Its nested transform factors remember the
two Bailey steps, while the final denominator is the original Bailey-pair
kernel at outer index `N`. -/
noncomputable def watsonEightPhiSummand
    (a q b c d e : ℂ) (N k : ℕ) : ℂ :=
  ((Upstream.finiteQPoch d q k * Upstream.finiteQPoch e q k *
          (a * q / (d * e)) ^ k) /
        (Upstream.finiteQPoch (a * q / d) q k *
          Upstream.finiteQPoch (a * q / e) q k) *
      ((Upstream.finiteQPoch b q k * Upstream.finiteQPoch c q k *
            (a * q / (b * c)) ^ k) /
          (Upstream.finiteQPoch (a * q / b) q k *
            Upstream.finiteQPoch (a * q / c) q k) *
        classicalUnitAlpha a q k)) /
    (Upstream.finiteQPochhammer q (N - k) *
      Upstream.finiteQPoch (a * q) q (N + k))

/-- The two-step finite Bailey identity as equality of explicit finite sums.
The proof only unfolds the two audited transforms and the Bailey beta kernel;
no analytic limit or hypergeometric summation is hidden in this bridge. -/
theorem finiteWatsonExplicitSumIdentity (a q b c d e : ℂ) (N : ℕ)
    (hunit : UnitPairRegular a q N)
    (hbc : TransformRegular a q b c N)
    (hde : TransformRegular a q d e N) :
    (∑ k ∈ Finset.range (N + 1),
        watsonFourPhiSummand a q b c d e N k) =
      ∑ k ∈ Finset.range (N + 1),
        watsonEightPhiSummand a q b c d e N k := by
  calc
    (∑ k ∈ Finset.range (N + 1),
        watsonFourPhiSummand a q b c d e N k) =
        watsonBeta a q b c d e N := by
      change (∑ k ∈ Finset.range (N + 1),
          watsonFourPhiSummand a q b c d e N k) =
        RNotesQseries.PartII.Ch09.BaileyTransformBeta
          a q d e (watsonSeedBeta a q b c) N
      rw [RNotesQseries.PartII.Ch09.BaileyTransformBeta_eq_sum_coeff]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    _ = Upstream.Bailey.Beta a q (watsonAlpha a q b c d e) N :=
      finiteWatsonBaileyIdentity a q b c d e N hunit hbc hde
    _ = ∑ k ∈ Finset.range (N + 1),
        watsonEightPhiSummand a q b c d e N k := by
      rw [Upstream.Bailey.beta_eq_sum]
      apply Finset.sum_congr rfl
      intro k _
      rfl

/-! ## Cauchy recentering of a terminating sum

The later bilateral limit replaces a terminating index `0 ≤ k ≤ 2N` by the
centered integer index `j = k-N`.  The two generic lemmas below isolate that
finite reindexing from all hypergeometric algebra.
-/

/-- A centered range splits in source traversal order into its strictly
negative and nonnegative blocks.  The negative block is reflected so its
natural index `m` represents the integer `-m-1`. -/
theorem centeredRangeSum_neg_pos
    {R : Type*} [AddCommMonoid R] (F : ℤ → R) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N + 1),
        F ((k : ℤ) - (N : ℤ))) =
      (∑ m ∈ Finset.range N, F (Int.negSucc m)) +
        ∑ n ∈ Finset.range (N + 1), F (n : ℤ) := by
  have hlen : 2 * N + 1 = N + (N + 1) := by omega
  have hposIndex (n : ℕ) :
      (((N + n : ℕ) : ℤ) - (N : ℤ)) = (n : ℤ) := by
    omega
  have hnegIndex (m : ℕ) (hm : m < N) :
      (((N - 1 - m : ℕ) : ℤ) - (N : ℤ)) = Int.negSucc m := by
    rw [Int.negSucc_eq]
    omega
  have hneg :
      (∑ k ∈ Finset.range N, F ((k : ℤ) - (N : ℤ))) =
        ∑ m ∈ Finset.range N, F (Int.negSucc m) := by
    calc
      (∑ k ∈ Finset.range N, F ((k : ℤ) - (N : ℤ))) =
          ∑ m ∈ Finset.range N,
            F (((N - 1 - m : ℕ) : ℤ) - (N : ℤ)) := by
        exact (Finset.sum_range_reflect
          (fun k : ℕ => F ((k : ℤ) - (N : ℤ))) N).symm
      _ = ∑ m ∈ Finset.range N, F (Int.negSucc m) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hnegIndex m (Finset.mem_range.mp hm)]
  have hpos :
      (∑ n ∈ Finset.range (N + 1),
          F (((N + n : ℕ) : ℤ) - (N : ℤ))) =
        ∑ n ∈ Finset.range (N + 1), F (n : ℤ) := by
    apply Finset.sum_congr rfl
    intro n _hn
    rw [hposIndex n]
  calc
    (∑ k ∈ Finset.range (2 * N + 1),
        F ((k : ℤ) - (N : ℤ))) =
        ∑ k ∈ Finset.range (N + (N + 1)),
          F ((k : ℤ) - (N : ℤ)) := by rw [hlen]
    _ = (∑ k ∈ Finset.range N, F ((k : ℤ) - (N : ℤ))) +
          ∑ n ∈ Finset.range (N + 1),
            F (((N + n : ℕ) : ℤ) - (N : ℤ)) := by
      exact Finset.sum_range_add
        (fun k : ℕ => F ((k : ℤ) - (N : ℤ))) N (N + 1)
    _ = (∑ m ∈ Finset.range N, F (Int.negSucc m)) +
          ∑ n ∈ Finset.range (N + 1), F (n : ℤ) := by
      rw [hneg, hpos]

/-- The Cauchy orientation used in the Watson limit: nonnegative indices
first and strictly negative indices second. -/
theorem centeredRangeSum
    {R : Type*} [AddCommMonoid R] (F : ℤ → R) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N + 1),
        F ((k : ℤ) - (N : ℤ))) =
      (∑ n ∈ Finset.range (N + 1), F (n : ℤ)) +
        ∑ m ∈ Finset.range N, F (Int.negSucc m) := by
  rw [centeredRangeSum_neg_pos F N, add_comm]

/-! ## The terminating `q^-N` parameter

The conventional Watson notation hides the finite Bailey kernel
`(q;q)_{N-k}` inside a numerator parameter `(q^-N;q)_k`.  The next identity
performs that conversion without division.  Its proof is a finite induction:
the new factor at step `k` is converted by
`(1-q^-N q^k)q^N = -q^k(1-q^(N-k))`, and the last factor is absorbed into
`(q;q)_{N-k}`.
-/

/-- Cleared terminating-parameter identity

`(q^-N;q)_k q^(Nk) (q;q)_{N-k}
  = (-1)^k q^(k choose 2) (q;q)_N`

for `k <= N`.  This is the elementary finite mechanism that introduces the
terminating numerator parameter in both standard sides of Watson's formula. -/
theorem terminatingParameter_cleared (q : ℂ) (hq : q ≠ 0)
    (N k : ℕ) (hk : k ≤ N) :
    Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ (N * k) *
        Upstream.finiteQPochhammer q (N - k) =
      (-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
        Upstream.finiteQPochhammer q N := by
  induction k generalizing N with
  | zero => simp [Upstream.finiteQPoch, Upstream.finiteQPochhammer]
  | succ k ih =>
      have hkN : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
      have hgap : N - k = (N - (k + 1)) + 1 := by omega
      have hpowGap : q ^ k * q ^ (N - k) = q ^ N := by
        rw [← pow_add, Nat.add_sub_of_le hkN]
      have hinv : q⁻¹ ^ N * q ^ N = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hq)]
      have hfactor :
          (1 - q⁻¹ ^ N * q ^ k) * q ^ N =
            -q ^ k * (1 - q ^ (N - k)) := by
        calc
          (1 - q⁻¹ ^ N * q ^ k) * q ^ N =
              q ^ N - (q⁻¹ ^ N * q ^ N) * q ^ k := by ring
          _ = q ^ N - q ^ k := by rw [hinv]; ring
          _ = -q ^ k * (1 - q ^ (N - k)) := by rw [← hpowGap]; ring
      have hpochGap :
          Upstream.finiteQPochhammer q (N - k) =
            Upstream.finiteQPochhammer q (N - (k + 1)) *
              (1 - q ^ (N - k)) := by
        rw [hgap]
        exact RNotesQseries.qPochhammer_succ q (N - (k + 1))
      have hchoose : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
        rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
        simp [Nat.choose_one_right, Nat.add_comm]
      rw [Upstream.finiteQPoch_succ, show N * (k + 1) = N * k + N by ring,
        pow_add]
      rw [show
          Upstream.finiteQPoch (q⁻¹ ^ N) q k *
                (1 - q⁻¹ ^ N * q ^ k) * (q ^ (N * k) * q ^ N) *
                Upstream.finiteQPochhammer q (N - (k + 1)) =
            Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ (N * k) *
              ((1 - q⁻¹ ^ N * q ^ k) * q ^ N) *
                Upstream.finiteQPochhammer q (N - (k + 1)) by ring,
        hfactor]
      rw [show
          Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ (N * k) *
                (-(q ^ k) * (1 - q ^ (N - k))) *
                Upstream.finiteQPochhammer q (N - (k + 1)) =
            -(q ^ k) *
              (Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ (N * k) *
                (Upstream.finiteQPochhammer q (N - (k + 1)) *
                  (1 - q ^ (N - k)))) by ring]
      rw [← hpochGap, ih N hkN, hchoose, pow_add, pow_succ]
      ring

/-! ## Complementary terminating parameter

Watson's conventional left kernel also contains a parameter paired with the
terminating factor.  The following cleared identity converts that parameter
without dividing by any finite q-Pochhammer product.  It is another elementary
finite induction, and therefore remains valid on singular parameter loci where
the usual quotient notation would be meaningless.
-/

/-- The triangular-number increment used in the complementary-parameter
induction. -/
private theorem choose_two_succ (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

/-- One factor of the complementary terminating parameter is exchanged for
the last unused factor of `(x;q)_N`.  The balancing relation is deliberately
stated without division. -/
private theorem watson_complement_step_cleared
    (x v q : ℂ) (N j : ℕ) (hj : j < N)
    (hrel : x * v * q ^ N = q) :
    (1 - v * q ^ j) * x * q ^ N =
      -q ^ (j + 1) * (1 - x * q ^ (N - 1 - j)) := by
  have hindex : (j + 1) + (N - 1 - j) = N := by omega
  have hpow : q ^ (j + 1) * q ^ (N - 1 - j) = q ^ N := by
    rw [← pow_add, hindex]
  have hkill : (v * q ^ j) * x * q ^ N = q ^ (j + 1) := by
    calc
      (v * q ^ j) * x * q ^ N = (x * v * q ^ N) * q ^ j := by ac_rfl
      _ = q * q ^ j := by rw [hrel]
      _ = q ^ (j + 1) := by rw [pow_succ]; ac_rfl
  have hrestore :
      q ^ (j + 1) * x * q ^ (N - 1 - j) = x * q ^ N := by
    calc
      q ^ (j + 1) * x * q ^ (N - 1 - j) =
          x * (q ^ (j + 1) * q ^ (N - 1 - j)) := by ac_rfl
      _ = x * q ^ N := by rw [hpow]
  calc
    (1 - v * q ^ j) * x * q ^ N =
        x * q ^ N - ((v * q ^ j) * x * q ^ N) := by ring
    _ = x * q ^ N - q ^ (j + 1) := by rw [hkill]
    _ = -q ^ (j + 1) + x * q ^ N := by ring
    _ = -q ^ (j + 1) +
        q ^ (j + 1) * x * q ^ (N - 1 - j) := by rw [← hrestore]
    _ = -q ^ (j + 1) * (1 - x * q ^ (N - 1 - j)) := by ring

/-- Cleared complementary-parameter identity

`(v;q)_k x^k q^(Nk) (x;q)_(N-k)
  = (-1)^k q^(k + choose k 2) (x;q)_N`

under the polynomial balancing relation `x v q^N = q`.  This is the second
finite mechanism needed to expose Watson's standard terminating kernel. -/
theorem watsonComplement_cleared
    (x v q : ℂ) (N k : ℕ) (hk : k ≤ N)
    (hrel : x * v * q ^ N = q) :
    Upstream.finiteQPoch v q k * x ^ k * q ^ (N * k) *
        Upstream.finiteQPoch x q (N - k) =
      (-1 : ℂ) ^ k * q ^ (k + Nat.choose k 2) *
        Upstream.finiteQPoch x q N := by
  revert hk
  induction k with
  | zero =>
      intro _hk
      simp
  | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have hk_le : k ≤ N := Nat.le_of_lt hkN
      have hNsub : N - k = (N - (k + 1)) + 1 := by omega
      have hNsubStep : N - (k + 1) = N - 1 - k := by omega
      have hxsplit :
          Upstream.finiteQPoch x q (N - k) =
            Upstream.finiteQPoch x q (N - (k + 1)) *
              (1 - x * q ^ (N - 1 - k)) := by
        calc
          Upstream.finiteQPoch x q (N - k) =
              Upstream.finiteQPoch x q ((N - (k + 1)) + 1) :=
            congrArg (Upstream.finiteQPoch x q) hNsub
          _ = Upstream.finiteQPoch x q (N - (k + 1)) *
                (1 - x * q ^ (N - (k + 1))) :=
            Upstream.finiteQPoch_succ x q (N - (k + 1))
          _ = Upstream.finiteQPoch x q (N - (k + 1)) *
                (1 - x * q ^ (N - 1 - k)) := by rw [hNsubStep]
      have hqsplitN : q ^ (N * (k + 1)) = q ^ (N * k) * q ^ N := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
      have hstep :=
        watson_complement_step_cleared x v q N k hkN hrel
      have hchoose :
          Nat.choose (k + 1) 2 = Nat.choose k 2 + k := choose_two_succ k
      have hexp :
          (k + Nat.choose k 2) + (k + 1) =
            (k + 1) + Nat.choose (k + 1) 2 := by
        rw [hchoose]
        omega
      have hsignPow :
          (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) ^ k * (-1 : ℂ) := by
        rw [pow_succ]
      have hnegq : -q ^ (k + 1) = (-1 : ℂ) * q ^ (k + 1) := by ring
      calc
        Upstream.finiteQPoch v q (k + 1) * x ^ (k + 1) *
              q ^ (N * (k + 1)) *
              Upstream.finiteQPoch x q (N - (k + 1)) =
            (Upstream.finiteQPoch v q k * x ^ k * q ^ (N * k) *
                Upstream.finiteQPoch x q (N - (k + 1))) *
              ((1 - v * q ^ k) * x * q ^ N) := by
          rw [Upstream.finiteQPoch_succ v q k, pow_succ x k, hqsplitN]
          ac_rfl
        _ = (Upstream.finiteQPoch v q k * x ^ k * q ^ (N * k) *
                Upstream.finiteQPoch x q (N - (k + 1))) *
              (-q ^ (k + 1) * (1 - x * q ^ (N - 1 - k))) := by
          rw [hstep]
        _ = (Upstream.finiteQPoch v q k * x ^ k * q ^ (N * k) *
                (Upstream.finiteQPoch x q (N - (k + 1)) *
                  (1 - x * q ^ (N - 1 - k)))) *
              (-q ^ (k + 1)) := by
          ac_rfl
        _ = (Upstream.finiteQPoch v q k * x ^ k * q ^ (N * k) *
                Upstream.finiteQPoch x q (N - k)) *
              (-q ^ (k + 1)) := by
          rw [← hxsplit]
        _ = ((-1 : ℂ) ^ k * q ^ (k + Nat.choose k 2) *
                Upstream.finiteQPoch x q N) *
              (-q ^ (k + 1)) := by
          rw [ih hk_le]
        _ = (((-1 : ℂ) ^ k * (-1 : ℂ)) *
                (q ^ (k + Nat.choose k 2) * q ^ (k + 1))) *
              Upstream.finiteQPoch x q N := by
          rw [hnegq]
          ac_rfl
        _ = (((-1 : ℂ) ^ k * (-1 : ℂ)) *
                q ^ ((k + Nat.choose k 2) + (k + 1))) *
              Upstream.finiteQPoch x q N := by
          rw [← pow_add]
        _ = (-1 : ℂ) ^ (k + 1) *
              q ^ ((k + Nat.choose k 2) + (k + 1)) *
              Upstream.finiteQPoch x q N := by
          rw [← hsignPow]
        _ = (-1 : ℂ) ^ (k + 1) *
              q ^ ((k + 1) + Nat.choose (k + 1) 2) *
              Upstream.finiteQPoch x q N := by
          rw [hexp]

/-- The two cleared terminating-parameter identities combine to exchange the
left and right finite Watson kernels.  Cancellation uses only the nonzero
monomial `q^(Nk)`; no finite-product regularity assumption is introduced. -/
theorem watsonLeftKernel_cleared
    (x v q : ℂ) (N k : ℕ) (hk : k ≤ N) (hq : q ≠ 0)
    (hrel : x * v * q ^ N = q) :
    Upstream.finiteQPoch x q N *
        Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ k *
        Upstream.finiteQPochhammer q (N - k) =
      x ^ k * Upstream.finiteQPoch x q (N - k) *
        Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch v q k := by
  have hcomp := watsonComplement_cleared x v q N k hk hrel
  have hterm :
      Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ (N * k) *
          Upstream.finiteQPochhammer q (N - k) =
        (-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
          Upstream.finiteQPochhammer q N := by
    simpa using terminatingParameter_cleared q hq N k hk
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero (N * k) hq
  apply mul_right_cancel₀ hqNk
  calc
    (Upstream.finiteQPoch x q N *
          Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ k *
          Upstream.finiteQPochhammer q (N - k)) * q ^ (N * k) =
        Upstream.finiteQPoch x q N * q ^ k *
          (Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ (N * k) *
            Upstream.finiteQPochhammer q (N - k)) := by
      ac_rfl
    _ = Upstream.finiteQPoch x q N * q ^ k *
          ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
            Upstream.finiteQPochhammer q N) := by
      rw [hterm]
    _ = ((-1 : ℂ) ^ k * q ^ (k + Nat.choose k 2) *
            Upstream.finiteQPoch x q N) *
          Upstream.finiteQPochhammer q N := by
      rw [pow_add]
      ac_rfl
    _ = (Upstream.finiteQPoch v q k * x ^ k * q ^ (N * k) *
            Upstream.finiteQPoch x q (N - k)) *
          Upstream.finiteQPochhammer q N := by
      rw [← hcomp]
    _ = (x ^ k * Upstream.finiteQPoch x q (N - k) *
            Upstream.finiteQPochhammer q N *
            Upstream.finiteQPoch v q k) * q ^ (N * k) := by
      ac_rfl

/-! ## Conventional terminating `4phi3` coordinates -/

/-- Abstract quotient algebra for the Watson `4phi3` normalization.  The
finite q-Pochhammer products are supplied later as opaque scalar arguments,
so `field_simp` never expands a hypergeometric term. -/
private theorem fourPhiQuotient_algebra
    {K : Type*} [Field K]
    (P Q A Y X T U V Z R D B W : K)
    (hR : R ≠ 0) (hD : D ≠ 0) (hB : B ≠ 0) (hW : W ≠ 0)
    (hkernel : U * V * Z * D = X * T * Q * W) :
    (Q * P) * ((A * X * T) / (R * D) * (Y / B)) =
      (P * U / R) * (((V * A * Y) / (B * W)) * Z) := by
  field_simp [hR, hD, hB, hW]
  calc
    Q * P * A * X * T * Y * W =
        P * A * Y * (X * T * Q * W) := by ac_rfl
    _ = P * A * Y * (U * V * Z * D) := by rw [← hkernel]
    _ = P * A * D * Y * U * V * Z := by ac_rfl

/-- Abstract quotient algebra for the square-root-free `8phi7` side.  Every
finite product is an opaque scalar; the only mathematical input is the
cleared active kernel. -/
private theorem eightPhiQuotient_algebra
    {K : Type*} [Field K]
    (QN AQN X Y S AT T Z QT AQNT
      AP BP CP DP EP R H QK BK CK DK EK : K)
    (hH : H ≠ 0) (hQK : QK ≠ 0) (hBK : BK ≠ 0)
    (hCK : CK ≠ 0) (hDK : DK ≠ 0) (hEK : EK ≠ 0)
    (hQT : QT ≠ 0) (hAQNT : AQNT ≠ 0) (hAT : AT ≠ 0)
    (hkernel : QN * AQN * X * Y * S * AT = T * Z * QT * AQNT) :
    (QN * AQN) *
        (((DP * EP * X) / (DK * EK) *
            ((BP * CP * Y) / (BK * CK) *
              ((AP * R * S) / (QK * H)))) /
          (QT * AQNT)) =
      (R / H) *
        ((AP * BP * CP * DP * EP * T) /
          (QK * BK * CK * DK * EK * AT)) * Z := by
  field_simp [hH, hQK, hBK, hCK, hDK, hEK, hQT, hAQNT, hAT]
  calc
    QN * AQN * DP * EP * X * BP * CP * Y * AP * R * S * AT =
        DP * EP * BP * CP * AP * R *
          (QN * AQN * X * Y * S * AT) := by
      ac_rfl
    _ = DP * EP * BP * CP * AP * R * (T * Z * QT * AQNT) := by
      rw [hkernel]
    _ = DP * EP * BP * CP * AP * R * QT * AQNT * T * Z := by
      ac_rfl

/-- The conventional terminating `4phi3` coefficient on Watson's right side,
with upper parameters `q^-N,d,e,aq/(bc)`, lower parameters
`q,aq/b,aq/c,de*q^-N/a`, and argument `q`. -/
noncomputable def watsonStandardFourPhiTerm
    (a q b c d e : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      Upstream.finiteQPoch d q k * Upstream.finiteQPoch e q k *
      Upstream.finiteQPoch (a * q / (b * c)) q k) /
    (Upstream.finiteQPochhammer q k *
      Upstream.finiteQPoch (a * q / b) q k *
      Upstream.finiteQPoch (a * q / c) q k *
      Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q k) *
    q ^ k

/-- The finite product prefactor in Watson's terminating transformation:
`(aq;q)_N (aq/de;q)_N / ((aq/d;q)_N (aq/e;q)_N)`. -/
noncomputable def watsonStandardPrefactor
    (a q d e : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q N *
      Upstream.finiteQPoch (a * q / (d * e)) q N /
    (Upstream.finiteQPoch (a * q / d) q N *
      Upstream.finiteQPoch (a * q / e) q N)

/-- The conventional square-root-free terminating very-well-poised
`8phi7` coefficient.  The factor `(1-aq^(2k))/(1-a)` replaces the usual pair
of square-root parameters. -/
noncomputable def watsonStandardEightPhiTerm
    (a q b c d e : ℂ) (N k : ℕ) : ℂ :=
  (1 - a * q ^ (2 * k)) / (1 - a) *
    ((Upstream.finiteQPoch a q k * Upstream.finiteQPoch b q k *
        Upstream.finiteQPoch c q k * Upstream.finiteQPoch d q k *
        Upstream.finiteQPoch e q k *
        Upstream.finiteQPoch (q⁻¹ ^ N) q k) /
      (Upstream.finiteQPoch q q k *
        Upstream.finiteQPoch (a * q / b) q k *
        Upstream.finiteQPoch (a * q / c) q k *
        Upstream.finiteQPoch (a * q / d) q k *
        Upstream.finiteQPoch (a * q / e) q k *
        Upstream.finiteQPoch (a * q ^ (N + 1)) q k)) *
    (a ^ 2 * q ^ (N + 2) / (b * c * d * e)) ^ k

/-- The source parameters `x=aq/(de)` and `v=de*q^-N/a` satisfy the
division-free balance used by the complementary terminating identity. -/
theorem watsonStandard_balance (a q d e : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0) :
    (a * q / (d * e)) * (d * e * q⁻¹ ^ N / a) * q ^ N = q := by
  have hde : d * e ≠ 0 := mul_ne_zero hd he
  have hqpowCancel : q⁻¹ ^ N * q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hq)]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    ((a * q) * (d * e)⁻¹) * ((d * e * q⁻¹ ^ N) * a⁻¹) * q ^ N =
        (a * a⁻¹) * ((d * e)⁻¹ * (d * e)) *
          (q⁻¹ ^ N * q ^ N) * q := by
      ac_rfl
    _ = q := by
      rw [mul_inv_cancel₀ ha, inv_mul_cancel₀ hde, hqpowCancel]
      simp

/-- The exact cleared cross-kernel behind the conventional `4phi3`
normalization.  No common finite q-Pochhammer factor is cancelled. -/
theorem watsonStandardFourPhiKernel_cleared
    (a q d e : ℂ) (N k : ℕ) (hk : k ≤ N)
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0) :
    Upstream.finiteQPoch (a * q / (d * e)) q N *
        Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ k *
        Upstream.finiteQPochhammer q (N - k) =
      (a * q / (d * e)) ^ k *
        Upstream.finiteQPoch (a * q / (d * e)) q (N - k) *
        Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q k := by
  exact watsonLeftKernel_cleared
    (a * q / (d * e)) (d * e * q⁻¹ ^ N / a) q N k hk hq
    (watsonStandard_balance a q d e N ha hd he hq)

/-- On the ordinary quotient locus, the raw Bailey-transform summand becomes
Watson's conventional terminating `4phi3` coefficient multiplied by the
standard finite product prefactor.  All division is handled by the abstract
scalar lemma `fourPhiQuotient_algebra`; finite products remain opaque. -/
theorem watsonFourPhiSummand_eq_standard
    (a q b c d e : ℂ) (N k : ℕ) (hk : k ≤ N)
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0)
    (hD : Upstream.finiteQPoch (a * q / d) q N ≠ 0)
    (hE : Upstream.finiteQPoch (a * q / e) q N ≠ 0)
    (hQtail : Upstream.finiteQPochhammer q (N - k) ≠ 0)
    (hQk : Upstream.finiteQPochhammer q k ≠ 0)
    (hB : Upstream.finiteQPoch (a * q / b) q k ≠ 0)
    (hC : Upstream.finiteQPoch (a * q / c) q k ≠ 0)
    (hV : Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q k ≠ 0) :
    (Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch (a * q) q N) *
        watsonFourPhiSummand a q b c d e N k =
      watsonStandardPrefactor a q d e N *
        watsonStandardFourPhiTerm a q b c d e N k := by
  have hR :
      Upstream.finiteQPoch (a * q / d) q N *
          Upstream.finiteQPoch (a * q / e) q N ≠ 0 :=
    mul_ne_zero hD hE
  have hLower :
      Upstream.finiteQPochhammer q k *
          Upstream.finiteQPoch (a * q / b) q k *
          Upstream.finiteQPoch (a * q / c) q k ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQk hB) hC
  have hkernel := watsonStandardFourPhiKernel_cleared
    a q d e N k hk ha hd he hq
  have halgebra := fourPhiQuotient_algebra
    (P := Upstream.finiteQPoch (a * q) q N)
    (Q := Upstream.finiteQPochhammer q N)
    (A := Upstream.finiteQPoch d q k * Upstream.finiteQPoch e q k)
    (Y := Upstream.finiteQPoch (a * q / (b * c)) q k)
    (X := (a * q / (d * e)) ^ k)
    (T := Upstream.finiteQPoch (a * q / (d * e)) q (N - k))
    (U := Upstream.finiteQPoch (a * q / (d * e)) q N)
    (V := Upstream.finiteQPoch (q⁻¹ ^ N) q k)
    (Z := q ^ k)
    (R := Upstream.finiteQPoch (a * q / d) q N *
      Upstream.finiteQPoch (a * q / e) q N)
    (D := Upstream.finiteQPochhammer q (N - k))
    (B := Upstream.finiteQPochhammer q k *
      Upstream.finiteQPoch (a * q / b) q k *
      Upstream.finiteQPoch (a * q / c) q k)
    (W := Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q k)
    hR hQtail hLower hV hkernel
  unfold watsonFourPhiSummand watsonStandardPrefactor
    watsonStandardFourPhiTerm
  convert halgebra using 1 <;> (try rfl) <;> ring

/-- Sum-level normalization of Watson's finite `4phi3` side.  The hypotheses
are pointwise because this lemma records the exact ordinary-quotient locus;
later source specializations may derive them from stronger endpoint product
conditions. -/
theorem watsonFourPhiSum_eq_standard
    (a q b c d e : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0)
    (hD : Upstream.finiteQPoch (a * q / d) q N ≠ 0)
    (hE : Upstream.finiteQPoch (a * q / e) q N ≠ 0)
    (hQtail : ∀ k ≤ N, Upstream.finiteQPochhammer q (N - k) ≠ 0)
    (hQk : ∀ k ≤ N, Upstream.finiteQPochhammer q k ≠ 0)
    (hB : ∀ k ≤ N, Upstream.finiteQPoch (a * q / b) q k ≠ 0)
    (hC : ∀ k ≤ N, Upstream.finiteQPoch (a * q / c) q k ≠ 0)
    (hV : ∀ k ≤ N,
      Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q k ≠ 0) :
    (Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch (a * q) q N) *
        (∑ k ∈ Finset.range (N + 1),
          watsonFourPhiSummand a q b c d e N k) =
      watsonStandardPrefactor a q d e N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm a q b c d e N k := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact watsonFourPhiSummand_eq_standard a q b c d e N k hkN
    ha hd he hq hD hE (hQtail k hkN) (hQk k hkN)
    (hB k hkN) (hC k hkN) (hV k hkN)

/-! ## Square-root-free terminating `8phi7` kernel -/

/-- Splitting `(aq;q)_(N+k)` at `N` produces the conventional lower
parameter `(aq^(N+1);q)_k`. -/
theorem watsonAq_tail (a q : ℂ) (N k : ℕ) :
    Upstream.finiteQPoch (a * q) q (N + k) =
      Upstream.finiteQPoch (a * q) q N *
        Upstream.finiteQPoch (a * q ^ (N + 1)) q k := by
  rw [finiteQPoch_add]
  congr 2
  rw [pow_succ]
  ring

/-- Active normalization of Watson's finite very-well-poised side.  The
terminating parameter absorbs the sign and triangular power from the unit
Bailey alpha, while the finite q-Pochhammer addition law supplies the
`(aq^(N+1);q)_k` denominator.  No finite product is cancelled. -/
theorem watsonEightPhiCore_cleared
    (a x y q : ℂ) (N k : ℕ) (hq : q ≠ 0) (hk : k ≤ N) :
    Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch (a * q) q N *
        x ^ k * y ^ k *
        ((-1 : ℂ) ^ k * q ^ Nat.choose k 2) *
        Upstream.finiteQPoch (a * q ^ (N + 1)) q k =
      Upstream.finiteQPoch (q⁻¹ ^ N) q k *
        (x * y * q ^ N) ^ k *
        Upstream.finiteQPochhammer q (N - k) *
        Upstream.finiteQPoch (a * q) q (N + k) := by
  have hterm := terminatingParameter_cleared q hq N k hk
  have htail := watsonAq_tail a q N k
  have hpow :
      (x * y * q ^ N) ^ k = x ^ k * y ^ k * q ^ (N * k) := by
    rw [mul_pow, mul_pow, pow_mul]
  calc
    Upstream.finiteQPochhammer q N *
          Upstream.finiteQPoch (a * q) q N * x ^ k * y ^ k *
          ((-1 : ℂ) ^ k * q ^ Nat.choose k 2) *
          Upstream.finiteQPoch (a * q ^ (N + 1)) q k =
        Upstream.finiteQPoch (a * q) q N *
          Upstream.finiteQPoch (a * q ^ (N + 1)) q k *
          x ^ k * y ^ k *
          (((-1 : ℂ) ^ k * q ^ Nat.choose k 2) *
            Upstream.finiteQPochhammer q N) := by
      ac_rfl
    _ = Upstream.finiteQPoch (a * q) q N *
          Upstream.finiteQPoch (a * q ^ (N + 1)) q k *
          x ^ k * y ^ k *
          (Upstream.finiteQPoch (q⁻¹ ^ N) q k * q ^ (N * k) *
            Upstream.finiteQPochhammer q (N - k)) := by
      rw [← hterm]
    _ = Upstream.finiteQPoch (q⁻¹ ^ N) q k *
          (x * y * q ^ N) ^ k *
          Upstream.finiteQPochhammer q (N - k) *
          (Upstream.finiteQPoch (a * q) q N *
            Upstream.finiteQPoch (a * q ^ (N + 1)) q k) := by
      rw [hpow]
      ac_rfl
    _ = Upstream.finiteQPoch (q⁻¹ ^ N) q k *
          (x * y * q ^ N) ^ k *
          Upstream.finiteQPochhammer q (N - k) *
          Upstream.finiteQPoch (a * q) q (N + k) := by
      rw [← htail]

/-- The product of the two Bailey-transform arguments and `q^N` is exactly
the conventional terminating Watson argument. -/
theorem watsonStandard_argument (a q b c d e : ℂ) (N : ℕ)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    (a * q / (d * e)) * (a * q / (b * c)) * q ^ N =
      a ^ 2 * q ^ (N + 2) / (b * c * d * e) := by
  rw [pow_add, pow_two]
  field_simp [hb, hc, hd, he]

/-- Source-parameter specialization of the cleared `8phi7` kernel.  This is
the complete sign and exponent normalization before quotient regularity is
introduced. -/
theorem watsonStandardEightPhiCore_cleared
    (a q b c d e : ℂ) (N k : ℕ) (hq : q ≠ 0) (hk : k ≤ N)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch (a * q) q N *
        (a * q / (d * e)) ^ k * (a * q / (b * c)) ^ k *
        ((-1 : ℂ) ^ k * q ^ Nat.choose k 2) *
        Upstream.finiteQPoch (a * q ^ (N + 1)) q k =
      Upstream.finiteQPoch (q⁻¹ ^ N) q k *
        (a ^ 2 * q ^ (N + 2) / (b * c * d * e)) ^ k *
        Upstream.finiteQPochhammer q (N - k) *
        Upstream.finiteQPoch (a * q) q (N + k) := by
  rw [← watsonStandard_argument a q b c d e N hb hc hd he]
  exact watsonEightPhiCore_cleared a
    (a * q / (d * e)) (a * q / (b * c)) q N k hq hk

/-- On the literal quotient locus, the raw right Bailey summand is exactly
the conventional square-root-free terminating `8phi7` coefficient.  The
apparent pole at `a=1` belongs only to this quotient presentation and is
handled separately by polynomial continuation. -/
theorem watsonEightPhiSummand_eq_standard
    (a q b c d e : ℂ) (N k : ℕ) (hk : k ≤ N)
    (hq : q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (h1a : 1 - a ≠ 0)
    (hQk : Upstream.finiteQPoch q q k ≠ 0)
    (hB : Upstream.finiteQPoch (a * q / b) q k ≠ 0)
    (hC : Upstream.finiteQPoch (a * q / c) q k ≠ 0)
    (hD : Upstream.finiteQPoch (a * q / d) q k ≠ 0)
    (hE : Upstream.finiteQPoch (a * q / e) q k ≠ 0)
    (hQtail : Upstream.finiteQPochhammer q (N - k) ≠ 0)
    (hAQNk : Upstream.finiteQPoch (a * q) q (N + k) ≠ 0) :
    (Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch (a * q) q N) *
        watsonEightPhiSummand a q b c d e N k =
      watsonStandardEightPhiTerm a q b c d e N k := by
  have hAQsplit :
      Upstream.finiteQPoch (a * q) q N *
          Upstream.finiteQPoch (a * q ^ (N + 1)) q k ≠ 0 := by
    rw [← watsonAq_tail a q N k]
    exact hAQNk
  have hAtail :
      Upstream.finiteQPoch (a * q ^ (N + 1)) q k ≠ 0 :=
    right_ne_zero_of_mul hAQsplit
  have hkernel := watsonStandardEightPhiCore_cleared
    a q b c d e N k hq hk hb hc hd he
  have halgebra := eightPhiQuotient_algebra
    (QN := Upstream.finiteQPochhammer q N)
    (AQN := Upstream.finiteQPoch (a * q) q N)
    (X := (a * q / (d * e)) ^ k)
    (Y := (a * q / (b * c)) ^ k)
    (S := (-1 : ℂ) ^ k * q ^ Nat.choose k 2)
    (AT := Upstream.finiteQPoch (a * q ^ (N + 1)) q k)
    (T := Upstream.finiteQPoch (q⁻¹ ^ N) q k)
    (Z := (a ^ 2 * q ^ (N + 2) / (b * c * d * e)) ^ k)
    (QT := Upstream.finiteQPochhammer q (N - k))
    (AQNT := Upstream.finiteQPoch (a * q) q (N + k))
    (AP := Upstream.finiteQPoch a q k)
    (BP := Upstream.finiteQPoch b q k)
    (CP := Upstream.finiteQPoch c q k)
    (DP := Upstream.finiteQPoch d q k)
    (EP := Upstream.finiteQPoch e q k)
    (R := 1 - a * q ^ (2 * k))
    (H := 1 - a)
    (QK := Upstream.finiteQPoch q q k)
    (BK := Upstream.finiteQPoch (a * q / b) q k)
    (CK := Upstream.finiteQPoch (a * q / c) q k)
    (DK := Upstream.finiteQPoch (a * q / d) q k)
    (EK := Upstream.finiteQPoch (a * q / e) q k)
    h1a hQk hB hC hD hE hQtail hAQNk hAtail hkernel
  unfold watsonEightPhiSummand watsonStandardEightPhiTerm
    classicalUnitAlpha
  convert halgebra using 1 <;> (try rfl)
  all_goals ring

/-- Sum-level normalization of the square-root-free terminating `8phi7`
side under its exact pointwise quotient regularity conditions. -/
theorem watsonEightPhiSum_eq_standard
    (a q b c d e : ℂ) (N : ℕ)
    (hq : q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (h1a : 1 - a ≠ 0)
    (hQk : ∀ k ≤ N, Upstream.finiteQPoch q q k ≠ 0)
    (hB : ∀ k ≤ N, Upstream.finiteQPoch (a * q / b) q k ≠ 0)
    (hC : ∀ k ≤ N, Upstream.finiteQPoch (a * q / c) q k ≠ 0)
    (hD : ∀ k ≤ N, Upstream.finiteQPoch (a * q / d) q k ≠ 0)
    (hE : ∀ k ≤ N, Upstream.finiteQPoch (a * q / e) q k ≠ 0)
    (hQtail : ∀ k ≤ N, Upstream.finiteQPochhammer q (N - k) ≠ 0)
    (hAQNk : ∀ k ≤ N, Upstream.finiteQPoch (a * q) q (N + k) ≠ 0) :
    (Upstream.finiteQPochhammer q N *
        Upstream.finiteQPoch (a * q) q N) *
        (∑ k ∈ Finset.range (N + 1),
          watsonEightPhiSummand a q b c d e N k) =
      ∑ k ∈ Finset.range (N + 1),
        watsonStandardEightPhiTerm a q b c d e N k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact watsonEightPhiSummand_eq_standard a q b c d e N k hkN
    hq hb hc hd he h1a (hQk k hkN) (hB k hkN) (hC k hkN)
    (hD k hkN) (hE k hkN) (hQtail k hkN) (hAQNk k hkN)

/-- Watson's conventional terminating square-root-free
`8phi7`-to-`4phi3` transformation.  The proof multiplies the raw Bailey
identity by its common normalization and uses the two sum bridges; it never
cancels that normalization, so no extra nonvanishing premise is hidden. -/
theorem finiteWatsonStandardIdentity
    (a q b c d e : ℂ) (N : ℕ)
    (hunit : UnitPairRegular a q N)
    (hbc : TransformRegular a q b c N)
    (hde : TransformRegular a q d e N)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0)
    (h1a : 1 - a ≠ 0)
    (hQhammer : ∀ k ≤ N, Upstream.finiteQPochhammer q k ≠ 0)
    (hQ : ∀ k ≤ N, Upstream.finiteQPoch q q k ≠ 0)
    (hQtail : ∀ k ≤ N, Upstream.finiteQPochhammer q (N - k) ≠ 0)
    (hB : ∀ k ≤ N, Upstream.finiteQPoch (a * q / b) q k ≠ 0)
    (hC : ∀ k ≤ N, Upstream.finiteQPoch (a * q / c) q k ≠ 0)
    (hD : ∀ k ≤ N, Upstream.finiteQPoch (a * q / d) q k ≠ 0)
    (hE : ∀ k ≤ N, Upstream.finiteQPoch (a * q / e) q k ≠ 0)
    (hV : ∀ k ≤ N,
      Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q k ≠ 0)
    (hAQNk : ∀ k ≤ N,
      Upstream.finiteQPoch (a * q) q (N + k) ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
        watsonStandardEightPhiTerm a q b c d e N k) =
      watsonStandardPrefactor a q d e N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm a q b c d e N k := by
  have hraw := finiteWatsonExplicitSumIdentity
    a q b c d e N hunit hbc hde
  have hfour := watsonFourPhiSum_eq_standard
    a q b c d e N ha hd he hq (hD N le_rfl) (hE N le_rfl)
    hQtail hQhammer hB hC hV
  have height := watsonEightPhiSum_eq_standard
    a q b c d e N hq hb hc hd he h1a hQ hB hC hD hE hQtail hAQNk
  calc
    (∑ k ∈ Finset.range (N + 1),
        watsonStandardEightPhiTerm a q b c d e N k) =
        (Upstream.finiteQPochhammer q N *
          Upstream.finiteQPoch (a * q) q N) *
          ∑ k ∈ Finset.range (N + 1),
            watsonEightPhiSummand a q b c d e N k := height.symm
    _ = (Upstream.finiteQPochhammer q N *
          Upstream.finiteQPoch (a * q) q N) *
          ∑ k ∈ Finset.range (N + 1),
            watsonFourPhiSummand a q b c d e N k := by
      exact congrArg
        (fun z : ℂ => (Upstream.finiteQPochhammer q N *
          Upstream.finiteQPoch (a * q) q N) * z) hraw.symm
    _ = watsonStandardPrefactor a q d e N *
          ∑ k ∈ Finset.range (N + 1),
            watsonStandardFourPhiTerm a q b c d e N k := hfour

/-! ## Endpoint regularity facade

The source specializations should not repeat every pointwise nonvanishing
field of the unit pair, the two Bailey transforms, and both quotient
normalizations.  A nonzero finite product at one endpoint already implies
that all its prefixes, individual factors, and shifted tails are nonzero.
The following facade packages exactly those endpoint products and derives the
larger internal interfaces without division. -/

/-- A nonzero finite q-Pochhammer product has every shorter prefix nonzero.
The proof splits the endpoint product at the requested prefix and uses no
cancellation. -/
theorem finiteQPoch_prefix_ne_zero_of_le (x q : ℂ) {m M : ℕ}
    (hm : m ≤ M) (hM : Upstream.finiteQPoch x q M ≠ 0) :
    Upstream.finiteQPoch x q m ≠ 0 := by
  intro hm₀
  apply hM
  calc
    Upstream.finiteQPoch x q M =
        Upstream.finiteQPoch x q (m + (M - m)) := by
      rw [Nat.add_sub_of_le hm]
    _ = Upstream.finiteQPoch x q m *
        Upstream.finiteQPoch (x * q ^ m) q (M - m) :=
      finiteQPoch_add x q m (M - m)
    _ = 0 := by rw [hm₀, zero_mul]

/-- A nonzero endpoint product makes every factor before that endpoint
nonzero. -/
theorem finiteQPoch_factor_ne_zero_of_lt (x q : ℂ) {j M : ℕ}
    (hj : j < M) (hM : Upstream.finiteQPoch x q M ≠ 0) :
    1 - x * q ^ j ≠ 0 := by
  have hpref := finiteQPoch_prefix_ne_zero_of_le x q
    (Nat.succ_le_iff.mpr hj) hM
  intro hfactor
  apply hpref
  rw [Upstream.finiteQPoch_succ, hfactor, mul_zero]

/-- Prefix nonvanishing transferred to the conventional `(q;q)_m`
notation used by the Bailey kernels. -/
theorem finiteQPochhammer_prefix_ne_zero_of_le (q : ℂ) {m M : ℕ}
    (hm : m ≤ M) (hM : Upstream.finiteQPoch q q M ≠ 0) :
    Upstream.finiteQPochhammer q m ≠ 0 := by
  have h := finiteQPoch_prefix_ne_zero_of_le q q hm hM
  simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using h

/-- Compact endpoint-product regularity for a terminating Watson identity.
Scalar nonzeros are separated from finite-product nonzeros.  The length
`2N+1` endpoint for `(a*q;q)` supplies both all prefixes through `2N` and
the last linear factor required by the transform kernels. -/
structure WatsonFiniteRegular
    (a q b c d e : ℂ) (N : ℕ) : Prop where
  scalars :
    a ≠ 0 ∧ q ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      d ≠ 0 ∧ e ≠ 0 ∧ 1 - a ≠ 0
  qN : Upstream.finiteQPoch q q N ≠ 0
  aq2N1 : Upstream.finiteQPoch (a * q) q (2 * N + 1) ≠ 0
  upperN :
    Upstream.finiteQPoch b q N ≠ 0 ∧
      Upstream.finiteQPoch c q N ≠ 0 ∧
      Upstream.finiteQPoch d q N ≠ 0 ∧
      Upstream.finiteQPoch e q N ≠ 0
  lowerN :
    Upstream.finiteQPoch (a * q / b) q N ≠ 0 ∧
      Upstream.finiteQPoch (a * q / c) q N ≠ 0 ∧
      Upstream.finiteQPoch (a * q / d) q N ≠ 0 ∧
      Upstream.finiteQPoch (a * q / e) q N ≠ 0
  balanceN1 :
    Upstream.finiteQPoch (a * q / (b * c)) q (N + 1) ≠ 0 ∧
      Upstream.finiteQPoch (a * q / (d * e)) q (N + 1) ≠ 0
  terminatingFourN :
    Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q N ≠ 0

/-- Endpoint data imply the classical unit-pair regularity through `N`. -/
theorem WatsonFiniteRegular.toUnitPairRegular
    {a q b c d e : ℂ} {N : ℕ}
    (h : WatsonFiniteRegular a q b c d e N) :
    UnitPairRegular a q N := by
  rcases h.scalars with ⟨ha, hq, hb, hc, hd, he, h1a⟩
  refine ⟨h1a, ?_, ?_, ?_, ?_⟩
  · intro m hm₁ hmN
    cases m with
    | zero => omega
    | succ j =>
        have hf := finiteQPoch_factor_ne_zero_of_lt q q
          (M := N) (j := j) (by omega) h.qN
        simpa [pow_succ, mul_comm] using hf
  · intro m hm
    cases m with
    | zero => simpa using h1a
    | succ j =>
        have hf := finiteQPoch_factor_ne_zero_of_lt (a * q) q
          (M := 2 * N + 1) (j := j) (by omega) h.aq2N1
        convert hf using 1 <;> (try rfl) <;> rw [pow_succ] <;> ring
  · intro m hm
    exact finiteQPoch_prefix_ne_zero_of_le q q hm h.qN
  · intro m hm
    exact finiteQPoch_prefix_ne_zero_of_le (a * q) q
      (by omega : m ≤ 2 * N + 1) h.aq2N1

/-- A generic endpoint package constructs either of the two Bailey-transform
regularity interfaces used by Watson's identity. -/
theorem transformRegular_of_endpoints
    (a q rho₁ rho₂ : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (hr₁ : rho₁ ≠ 0) (hr₂ : rho₂ ≠ 0)
    (hqN : Upstream.finiteQPoch q q N ≠ 0)
    (haq2N1 : Upstream.finiteQPoch (a * q) q (2 * N + 1) ≠ 0)
    (hr₁N : Upstream.finiteQPoch rho₁ q N ≠ 0)
    (hr₂N : Upstream.finiteQPoch rho₂ q N ≠ 0)
    (hE₁N : Upstream.finiteQPoch (a * q / rho₁) q N ≠ 0)
    (hE₂N : Upstream.finiteQPoch (a * q / rho₂) q N ≠ 0)
    (hBalN1 : Upstream.finiteQPoch (a * q / (rho₁ * rho₂)) q
      (N + 1) ≠ 0) :
    TransformRegular a q rho₁ rho₂ N := by
  refine ⟨hr₁, hr₂, ha, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact finiteQPoch_prefix_ne_zero_of_le _ _ hn hE₁N
  · intro n hn
    exact finiteQPoch_prefix_ne_zero_of_le _ _ hn hE₂N
  · intro j hj
    exact finiteQPoch_factor_ne_zero_of_lt _ _ hj hr₁N
  · intro j hj
    exact finiteQPoch_factor_ne_zero_of_lt _ _ hj hr₂N
  · intro m hm₁ hmN
    cases m with
    | zero => omega
    | succ j =>
        have hf := finiteQPoch_factor_ne_zero_of_lt q q
          (M := N) (j := j) (by omega) hqN
        simpa [pow_succ, mul_comm] using hf
  · intro m hm
    exact finiteQPoch_factor_ne_zero_of_lt (a * q) q
      (M := 2 * N + 1) (j := m) (by omega) haq2N1
  · intro m hm
    exact finiteQPochhammer_prefix_ne_zero_of_le q hm hqN
  · intro m hm
    exact finiteQPoch_prefix_ne_zero_of_le (a * q) q
      (by omega : m ≤ 2 * N + 1) haq2N1
  · intro m hm
    exact finiteQPoch_factor_ne_zero_of_lt
      (a * q / (rho₁ * rho₂)) q (M := N + 1) (j := m)
        (by omega) hBalN1
  · intro n hn j hj
    have hrho : (rho₁ * rho₂) ^ j ≠ 0 :=
      pow_ne_zero j (mul_ne_zero hr₁ hr₂)
    have h₁ := finiteQPoch_prefix_ne_zero_of_le
      (a * q / rho₁) q (hj.trans hn) hE₁N
    have h₂ := finiteQPoch_prefix_ne_zero_of_le
      (a * q / rho₂) q (hj.trans hn) hE₂N
    have hqpart := finiteQPochhammer_prefix_ne_zero_of_le q
      (by omega : n - j ≤ N) hqN
    have haqpart := finiteQPoch_prefix_ne_zero_of_le (a * q) q
      (by omega : n + j ≤ 2 * N + 1) haq2N1
    exact mul_ne_zero hrho
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) hqpart) haqpart)

/-- First Bailey-transform regularity projected from the common endpoint
package. -/
theorem WatsonFiniteRegular.toTransformRegularBC
    {a q b c d e : ℂ} {N : ℕ}
    (h : WatsonFiniteRegular a q b c d e N) :
    TransformRegular a q b c N := by
  rcases h.scalars with ⟨ha, hq, hb, hc, hd, he, h1a⟩
  rcases h.upperN with ⟨hbN, hcN, hdN, heN⟩
  rcases h.lowerN with ⟨hB, hC, hD, hE⟩
  exact transformRegular_of_endpoints a q b c N ha hq hb hc
    h.qN h.aq2N1 hbN hcN hB hC h.balanceN1.1

/-- Second Bailey-transform regularity projected from the common endpoint
package. -/
theorem WatsonFiniteRegular.toTransformRegularDE
    {a q b c d e : ℂ} {N : ℕ}
    (h : WatsonFiniteRegular a q b c d e N) :
    TransformRegular a q d e N := by
  rcases h.scalars with ⟨ha, hq, hb, hc, hd, he, h1a⟩
  rcases h.upperN with ⟨hbN, hcN, hdN, heN⟩
  rcases h.lowerN with ⟨hB, hC, hD, hE⟩
  exact transformRegular_of_endpoints a q d e N ha hq hd he
    h.qN h.aq2N1 hdN heN hD hE h.balanceN1.2

/-- Source-readable wrapper for the conventional terminating Watson
identity.  Every pointwise regularity premise of the internal theorem is
derived from `WatsonFiniteRegular`; the mathematical conclusion and proof
route are unchanged. -/
theorem finiteWatsonStandardIdentity_of_regular
    (a q b c d e : ℂ) (N : ℕ)
    (h : WatsonFiniteRegular a q b c d e N) :
    (∑ k ∈ Finset.range (N + 1),
        watsonStandardEightPhiTerm a q b c d e N k) =
      watsonStandardPrefactor a q d e N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm a q b c d e N k := by
  rcases h.scalars with ⟨ha, hq, hb, hc, hd, he, h1a⟩
  rcases h.lowerN with ⟨hBN, hCN, hDN, hEN⟩
  have hQ : ∀ k ≤ N, Upstream.finiteQPoch q q k ≠ 0 :=
    fun k hk => finiteQPoch_prefix_ne_zero_of_le q q hk h.qN
  have hQhammer :
      ∀ k ≤ N, Upstream.finiteQPochhammer q k ≠ 0 :=
    fun k hk => finiteQPochhammer_prefix_ne_zero_of_le q hk h.qN
  have hQtail :
      ∀ k ≤ N, Upstream.finiteQPochhammer q (N - k) ≠ 0 :=
    fun k _hk => finiteQPochhammer_prefix_ne_zero_of_le q
      (Nat.sub_le N k) h.qN
  have hB : ∀ k ≤ N,
      Upstream.finiteQPoch (a * q / b) q k ≠ 0 :=
    fun k hk => finiteQPoch_prefix_ne_zero_of_le _ _ hk hBN
  have hC : ∀ k ≤ N,
      Upstream.finiteQPoch (a * q / c) q k ≠ 0 :=
    fun k hk => finiteQPoch_prefix_ne_zero_of_le _ _ hk hCN
  have hD : ∀ k ≤ N,
      Upstream.finiteQPoch (a * q / d) q k ≠ 0 :=
    fun k hk => finiteQPoch_prefix_ne_zero_of_le _ _ hk hDN
  have hE : ∀ k ≤ N,
      Upstream.finiteQPoch (a * q / e) q k ≠ 0 :=
    fun k hk => finiteQPoch_prefix_ne_zero_of_le _ _ hk hEN
  have hV : ∀ k ≤ N,
      Upstream.finiteQPoch (d * e * q⁻¹ ^ N / a) q k ≠ 0 :=
    fun k hk => finiteQPoch_prefix_ne_zero_of_le _ _ hk h.terminatingFourN
  have hAQNk : ∀ k ≤ N,
      Upstream.finiteQPoch (a * q) q (N + k) ≠ 0 :=
    fun k hk => finiteQPoch_prefix_ne_zero_of_le _ _
      (by omega : N + k ≤ 2 * N + 1) h.aq2N1
  exact finiteWatsonStandardIdentity a q b c d e N
    h.toUnitPairRegular h.toTransformRegularBC h.toTransformRegularDE
    ha hb hc hd he hq h1a hQhammer hQ hQtail hB hC hD hE hV hAQNk

/-- The combined regularity interface is consistent at a nontrivial
truncation: explicit rational parameters satisfy the unit-pair and both
transform loci through level one.  Thus the hypotheses support a genuine
two-term Watson identity rather than only the tautological zeroth level. -/
theorem regularLoci_one_example :
    UnitPairRegular (2 : ℂ) (1 / 3) 1 ∧
      TransformRegular (2 : ℂ) (1 / 3) 3 4 1 ∧
      TransformRegular (2 : ℂ) (1 / 3) 5 6 1 := by
  norm_num [UnitPairRegular, TransformRegular, Upstream.finiteQPoch,
    Upstream.finiteQPochhammer, RNotesQseries.qPoch,
    RNotesQseries.qPochhammer]
  repeat' apply And.intro
  all_goals
    first
    | intro n hn j hj
      have hnCases : n = 0 ∨ n = 1 := by omega
      rcases hnCases with rfl | rfl
      · have hj0 : j = 0 := by omega
        subst j
        norm_num [RNotesQseries.qPoch,
          RNotesQseries.qPochhammer]
      · have hjCases : j = 0 ∨ j = 1 := by omega
        rcases hjCases with rfl | rfl <;>
          norm_num [RNotesQseries.qPoch,
            RNotesQseries.qPochhammer]
    | intro m hm1 hmN hz
      have hm : m = 1 := by omega
      subst m
      norm_num [RNotesQseries.qPoch,
        RNotesQseries.qPochhammer] at hz
    | intro m hm hz
      have hmCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hmCases with rfl | rfl | rfl <;>
        norm_num [RNotesQseries.qPoch,
          RNotesQseries.qPochhammer] at hz

end RNotes.Foundation.FiniteWatson


