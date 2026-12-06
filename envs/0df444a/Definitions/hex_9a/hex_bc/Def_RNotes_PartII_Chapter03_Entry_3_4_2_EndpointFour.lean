-- Prove2me | Definitions.hex_9a.hex_bc.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFour
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFour
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:58.145325+00:00
-- url     : https://prove2.me/theorems/9abcfee6-5250-5ebf-a590-88259a6a6b61
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_EndpointFour
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_EndpointFour` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_EndpointFour of the rnote repository at 10f18208.

import Definitions.hex_06.hex_4f.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointSpecialization

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: the positive transformed endpoint block

This file begins the Cauchy reflection of the homogeneous `4phi3` endpoint.
After the scalar normalization in `EndpointSpecialization`, the coefficient
is a quotient of three upper and three lower finite q-Pochhammer products.
Splitting all six products at the central index `N` separates the coefficient
at `k=N+n` into its central value and an explicit positive correction.

No finite product is cancelled in this layer.  The quotient factorization is
valid for Lean's totalized field division as well, while `q != 0` is used only
to identify the shifted parameters after the Cauchy cut.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-! ## Raw numerator and denominator -/

/-- Numerator of the reduced transformed endpoint coefficient.  The last
factor is the complete radius-dependent series monomial isolated by
`entryEndpointFourPhiTerm_eq_reduced`.
-/
noncomputable def entryEndpointFourRawNum
    (a q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch q Q k *
    (-a / q * Q ^ (N + 2)) ^ k

/-- Denominator of the reduced transformed endpoint coefficient.  Its three
families are respectively the ordinary base product and the centered
`aQ` and `aqQ` families.
-/
noncomputable def entryEndpointFourRawDen
    (a q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch (((a * q) * Q⁻¹ ^ N) * Q) Q k

/-- The reduced endpoint is definitionally the raw numerator divided by the
raw denominator.  This wrapper fixes the grouping used by both centered
halves.
-/
theorem entryEndpointFourReducedTerm_eq_raw
    (a q : ℂ) (N k : ℕ) :
    entryEndpointFourReducedTerm a q N k =
      entryEndpointFourRawNum a q N k /
        entryEndpointFourRawDen a q N k := by
  unfold entryEndpointFourReducedTerm entryEndpointFourRawNum
    entryEndpointFourRawDen
  dsimp only
  simp only [RNotesQseries.qPoch_q_eq_qPochhammer]
  rw [div_mul_eq_mul_div]

/-! ## Positive Cauchy tails -/

/-- Numerator left after splitting the coefficient at `k=N+n`.  The first
factor is the backward-facing truncation product; the other two are the
static `-aq` product and the forward tail of `(q;Q)_k`.  The final power is
the residual series monomial.
-/
noncomputable def entryEndpointFourPositiveNum
    (a q : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
    Upstream.finiteQPoch (-a * q) Q n *
    Upstream.finiteQPoch (q * Q ^ N) Q n *
    (-a / q * Q ^ (N + 2)) ^ n

/-- Denominator tail in the positive split.  These are precisely the
forward base tail and the static shifted products `(aQ;Q)_n` and
`(aqQ;Q)_n`.
-/
noncomputable def entryEndpointFourPositiveDen
    (a q : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
    Upstream.finiteQPoch (a * Q) Q n *
    Upstream.finiteQPoch (a * q * Q) Q n

/-- The positive transformed Cauchy correction is the quotient of the two
explicit tails.  It is kept as a total function; later regular-locus and
limit theorems supply the nonvanishing interpretation required by the
source.
-/
noncomputable def entryEndpointFourPositiveCorrection
    (a q : ℂ) (N n : ℕ) : ℂ :=
  entryEndpointFourPositiveNum a q N n /
    entryEndpointFourPositiveDen a q N n

/-- Splitting the raw numerator at `N` gives its central prefix times the
positive tail.  The proof is the finite q-Pochhammer addition law together
with the elementary split of the radius monomial.
-/
theorem entryEndpointFourRawNum_pos_split
    (a q : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryEndpointFourRawNum a q N (N + n) =
      entryEndpointFourRawNum a q N N *
        entryEndpointFourPositiveNum a q N n := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hc : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hshift₀ : Q⁻¹ ^ (2 * N) * Q ^ N = Q⁻¹ ^ N := by
    rw [show 2 * N = N + N by omega, pow_add, mul_assoc, hc, mul_one]
  have hshift₁ : ((-a * q) * Q⁻¹ ^ N) * Q ^ N = -a * q := by
    rw [mul_assoc, hc, mul_one]
  unfold entryEndpointFourRawNum entryEndpointFourPositiveNum
  dsimp only
  rw [finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q N n,
    finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add q Q N n, pow_add, hshift₀, hshift₁]
  ring

/-- The denominator has the parallel positive split.  The shifted centered
parameters become `aQ` and `aqQ`; no denominator nonvanishing is used.
-/
theorem entryEndpointFourRawDen_pos_split
    (a q : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryEndpointFourRawDen a q N (N + n) =
      entryEndpointFourRawDen a q N N *
        entryEndpointFourPositiveDen a q N n := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hc : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hshiftQ : Q * Q ^ N = Q ^ (N + 1) := by rw [pow_succ']
  have hshift₁ : ((a * Q) * Q⁻¹ ^ N) * Q ^ N = a * Q := by
    rw [mul_assoc, hc, mul_one]
  have hshift₂ : (((a * q) * Q⁻¹ ^ N) * Q) * Q ^ N =
      a * q * Q := by
    calc
      ((a * q) * Q⁻¹ ^ N) * Q * Q ^ N =
          (a * q) * (Q⁻¹ ^ N * Q ^ N) * Q := by ring
      _ = a * q * Q := by rw [hc]; ring
  unfold entryEndpointFourRawDen entryEndpointFourPositiveDen
  dsimp only
  rw [finiteQPoch_add Q Q N n,
    finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add (((a * q) * Q⁻¹ ^ N) * Q) Q N n,
    hshiftQ, hshift₁, hshift₂]
  ring

/-- Exact positive-index Cauchy factorization of the transformed endpoint.
The result remains algebraically true at zeros of the passive denominator;
`a!=0` and `q!=0` enter only through the preceding scalar normalization and
centered parameter shifts.
-/
theorem entryEndpointFourPhiTerm_pos_split
    (a q : ℂ) (N n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    entryEndpointFourPhiTerm a q N (N + n) =
      entryEndpointFourPhiTerm a q N N *
        entryEndpointFourPositiveCorrection a q N n := by
  rw [entryEndpointFourPhiTerm_eq_reduced a q N (N + n) ha hq,
    entryEndpointFourPhiTerm_eq_reduced a q N N ha hq,
    entryEndpointFourReducedTerm_eq_raw,
    entryEndpointFourReducedTerm_eq_raw,
    entryEndpointFourRawNum_pos_split a q N n hq,
    entryEndpointFourRawDen_pos_split a q N n hq]
  unfold entryEndpointFourPositiveCorrection
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- In centered integer notation, a nonnegative index `n` corresponds to the
natural Watson index `N+n`.  Combining this reindexing with the positive
split gives the exact homogeneous endpoint block used by the finite sum.
-/
theorem centeredHomogeneousFourPhiTerm_zero_natCast_split
    (a q : ℂ) (N n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    centeredHomogeneousFourPhiTerm a q 0 N (n : ℤ) =
      entryEndpointFourPhiTerm a q N N *
        entryEndpointFourPositiveCorrection a q N n := by
  rw [centeredHomogeneousFourPhiTerm_zero_eq_entryEndpoint a q N (n : ℤ)
    ha hq]
  have hindex : Int.toNat ((N : ℤ) + (n : ℤ)) = N + n := by omega
  rw [hindex, entryEndpointFourPhiTerm_pos_split a q N n ha hq]

/-! ## Strict-negative Cauchy tails -/

/-- Numerator tail removed when the natural Watson index moves backward from
`N` to `N-d`.  The three starting parameters are evaluated at that backward
cut, and the last factor records the removed `d` powers of the endpoint
monomial.
-/
noncomputable def entryEndpointFourNegativeTailNum
    (a q : ℂ) (N d : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ (N + d)) Q d *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch (q * Q ^ (N - d)) Q d *
    (-a / q * Q ^ (N + 2)) ^ d

/-- Denominator tail removed by the same backward cut.  The starts are the
base position `N-d+1` and the centered parameters `aQ^(1-d)` and
`aqQ^(1-d)`.
-/
noncomputable def entryEndpointFourNegativeTailDen
    (a q : ℂ) (N d : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q ^ (N - d + 1)) Q d *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch ((a * q * Q) * Q⁻¹ ^ d) Q d

/-- Regularity needed to divide the backward raw split.  The two fields are
exactly the removed numerator and denominator tails; no central coefficient
or target equality is hidden in this package.
-/
structure EntryEndpointFourNegativeTailRegular
    (a q : ℂ) (N d : ℕ) : Prop where
  numerator_ne_zero : entryEndpointFourNegativeTailNum a q N d ≠ 0
  denominator_ne_zero : entryEndpointFourNegativeTailDen a q N d ≠ 0

/-- The strict-negative correction reverses the removed tails: denominator
over numerator.  This orientation is forced by solving the central split for
the coefficient at `N-d`.
-/
noncomputable def entryEndpointFourNegativeCorrection
    (a q : ℂ) (N d : ℕ) : ℂ :=
  entryEndpointFourNegativeTailDen a q N d /
    entryEndpointFourNegativeTailNum a q N d

/-- Backward splitting of the transformed endpoint numerator.  When `d≤N`,
the central numerator is the numerator at `N-d` times the exact removed
tail.
-/
theorem entryEndpointFourRawNum_neg_split
    (a q : ℂ) (N d : ℕ) (hd : d ≤ N) (hq : q ≠ 0) :
    entryEndpointFourRawNum a q N N =
      entryEndpointFourRawNum a q N (N - d) *
        entryEndpointFourNegativeTailNum a q N d := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hNd : N - d + d = N := Nat.sub_add_cancel hd
  have hc : Q⁻¹ ^ (N - d) * Q ^ (N - d) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - d) hQ)]
  have hshift₀ : Q⁻¹ ^ (2 * N) * Q ^ (N - d) =
      Q⁻¹ ^ (N + d) := by
    rw [show 2 * N = (N + d) + (N - d) by omega, pow_add,
      mul_assoc, hc, mul_one]
  have hbase : Q⁻¹ ^ N * Q ^ (N - d) = Q⁻¹ ^ d := by
    have hpowN : Q ^ N = Q ^ d * Q ^ (N - d) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpowN]
    field_simp [hQ]
  have hshift₁ : ((-a * q) * Q⁻¹ ^ N) * Q ^ (N - d) =
      (-a * q) * Q⁻¹ ^ d := by rw [mul_assoc, hbase]
  have hp₀ := finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q (N - d) d
  have hp₁ := finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q (N - d) d
  have hp₂ := finiteQPoch_add q Q (N - d) d
  rw [hNd] at hp₀ hp₁ hp₂
  have hmonomial :
      (-a / q * Q ^ (N + 2)) ^ N =
        (-a / q * Q ^ (N + 2)) ^ (N - d) *
          (-a / q * Q ^ (N + 2)) ^ d := by
    rw [← pow_add, hNd]
  unfold entryEndpointFourRawNum entryEndpointFourNegativeTailNum
  dsimp only
  rw [hp₀, hp₁, hp₂, hshift₀, hshift₁, hmonomial]
  ring

/-- Backward splitting of the denominator.  It is division-free and hence
valid before the negative-tail regularity package is introduced.
-/
theorem entryEndpointFourRawDen_neg_split
    (a q : ℂ) (N d : ℕ) (hd : d ≤ N) (hq : q ≠ 0) :
    entryEndpointFourRawDen a q N N =
      entryEndpointFourRawDen a q N (N - d) *
        entryEndpointFourNegativeTailDen a q N d := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hNd : N - d + d = N := Nat.sub_add_cancel hd
  have hc : Q⁻¹ ^ (N - d) * Q ^ (N - d) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - d) hQ)]
  have hbase : Q⁻¹ ^ N * Q ^ (N - d) = Q⁻¹ ^ d := by
    have hpowN : Q ^ N = Q ^ d * Q ^ (N - d) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpowN]
    field_simp [hQ]
  have hshiftQ : Q * Q ^ (N - d) = Q ^ (N - d + 1) := by
    rw [pow_succ']
  have hshift₁ : ((a * Q) * Q⁻¹ ^ N) * Q ^ (N - d) =
      (a * Q) * Q⁻¹ ^ d := by rw [mul_assoc, hbase]
  have hshift₂ : (((a * q) * Q⁻¹ ^ N) * Q) * Q ^ (N - d) =
      (a * q * Q) * Q⁻¹ ^ d := by
    calc
      ((a * q) * Q⁻¹ ^ N) * Q * Q ^ (N - d) =
          (a * q) * (Q⁻¹ ^ N * Q ^ (N - d)) * Q := by ring
      _ = (a * q * Q) * Q⁻¹ ^ d := by rw [hbase]; ring
  have hp₀ := finiteQPoch_add Q Q (N - d) d
  have hp₁ := finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q (N - d) d
  have hp₂ := finiteQPoch_add
    (((a * q) * Q⁻¹ ^ N) * Q) Q (N - d) d
  rw [hNd] at hp₀ hp₁ hp₂
  unfold entryEndpointFourRawDen entryEndpointFourNegativeTailDen
  dsimp only
  rw [hp₀, hp₁, hp₂, hshiftQ, hshift₁, hshift₂]
  ring

/-- Exact quotient reconstruction for a backward Cauchy index.  Nonvanishing
is required only for the two removed tails, precisely because they are the
factors divided out when solving the central equality.
-/
theorem entryEndpointFourPhiTerm_neg_split
    (a q : ℂ) (N d : ℕ) (hd : d ≤ N) (ha : a ≠ 0) (hq : q ≠ 0)
    (hreg : EntryEndpointFourNegativeTailRegular a q N d) :
    entryEndpointFourPhiTerm a q N (N - d) =
      entryEndpointFourPhiTerm a q N N *
        entryEndpointFourNegativeCorrection a q N d := by
  rw [entryEndpointFourPhiTerm_eq_reduced a q N (N - d) ha hq,
    entryEndpointFourPhiTerm_eq_reduced a q N N ha hq,
    entryEndpointFourReducedTerm_eq_raw,
    entryEndpointFourReducedTerm_eq_raw,
    entryEndpointFourRawNum_neg_split a q N d hd hq,
    entryEndpointFourRawDen_neg_split a q N d hd hq]
  unfold entryEndpointFourNegativeCorrection
  simp only [div_eq_mul_inv, mul_inv]
  have hn := hreg.numerator_ne_zero
  have hd' := hreg.denominator_ne_zero
  symm
  calc
    entryEndpointFourRawNum a q N (N - d) *
          entryEndpointFourNegativeTailNum a q N d *
          ((entryEndpointFourRawDen a q N (N - d))⁻¹ *
            (entryEndpointFourNegativeTailDen a q N d)⁻¹) *
          (entryEndpointFourNegativeTailDen a q N d *
            (entryEndpointFourNegativeTailNum a q N d)⁻¹) =
        entryEndpointFourRawNum a q N (N - d) *
          entryEndpointFourNegativeTailNum a q N d *
          (entryEndpointFourRawDen a q N (N - d))⁻¹ *
          (entryEndpointFourNegativeTailDen a q N d)⁻¹ *
          entryEndpointFourNegativeTailDen a q N d *
          (entryEndpointFourNegativeTailNum a q N d)⁻¹ := by ring
    _ =
        entryEndpointFourRawNum a q N (N - d) *
          (entryEndpointFourRawDen a q N (N - d))⁻¹ *
          (entryEndpointFourNegativeTailNum a q N d *
            (entryEndpointFourNegativeTailNum a q N d)⁻¹) *
          ((entryEndpointFourNegativeTailDen a q N d)⁻¹ *
            entryEndpointFourNegativeTailDen a q N d) := by ring
    _ = entryEndpointFourRawNum a q N (N - d) *
        (entryEndpointFourRawDen a q N (N - d))⁻¹ := by
      rw [mul_inv_cancel₀ hn, inv_mul_cancel₀ hd']
      ring

/-- A centered strict-negative index `-(m+1)` is the natural index
`N-(m+1)`.  The theorem exposes the exact negative correction under its
minimal removed-tail regularity condition.
-/
theorem centeredHomogeneousFourPhiTerm_zero_negSucc_split
    (a q : ℂ) (N m : ℕ) (hm : m < N) (ha : a ≠ 0) (hq : q ≠ 0)
    (hreg : EntryEndpointFourNegativeTailRegular a q N (m + 1)) :
    centeredHomogeneousFourPhiTerm a q 0 N (Int.negSucc m) =
      entryEndpointFourPhiTerm a q N N *
        entryEndpointFourNegativeCorrection a q N (m + 1) := by
  rw [centeredHomogeneousFourPhiTerm_zero_eq_entryEndpoint a q N
    (Int.negSucc m) ha hq]
  have hindex :
      Int.toNat ((N : ℤ) + Int.negSucc m) = N - (m + 1) := by omega
  rw [hindex]
  exact entryEndpointFourPhiTerm_neg_split a q N (m + 1)
    (by omega) ha hq hreg

end RNotes.PartII.Chapter03.Entry_3_4_2


