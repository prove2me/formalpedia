-- Prove2me | Definitions.hex_38.hex_0d.Def_RNotes_Foundation_BaileyUnitPair
-- name    : RNotes_Foundation_BaileyUnitPair
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:43:17.029975+00:00
-- url     : https://prove2.me/theorems/380d3b25-e1fb-5578-82ad-2c7697c4d992
-- title:
--   Lost Notebook formalization support module Foundation.BaileyUnitPair
-- statement:
--   Support module `RNotes.Foundation.BaileyUnitPair` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.BaileyUnitPair of the rnote repository at 10f18208.

import Definitions.hex_21.hex_a9.Def_RNotes_Upstream_Bailey

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# An elementary telescope for the unit Bailey pair

The terminating `6phi5` seed needed for Watson's transformation can be
generated from the unit Bailey pair.  Instead of treating that pair as a
black-box hypergeometric summation, this file records a q-Gosper certificate
for its defining finite sum.  The certificate was discovered from the exact
successive-term ratio; all identities retained here are polynomial identities
checked by Lean.

Write `x=q^k` and `Q=q^N`.  The ratio of consecutive Bailey summands is

`(Q-x)(1-aq^2x^2)(1-ax) / ((1-ax^2)(1-qx)(1-aqQx))`.

The rational certificate

`C(x)=(x-1)(aQx-1)/((Q-1)(1-ax^2))`

satisfies `C(qx) R(x)-C(x)=1`.  Its numerator vanishes at the lower boundary
`x=1`, while at the upper boundary `x=Q` the certificate is `-1`.  These are
exactly the two boundary cancellations needed for the finite telescope.
-/

namespace RNotes.Foundation.BaileyUnitPair

open RNotes

/-! ## Cleared q-Gosper certificate -/

/-- Numerator of the elementary q-Gosper certificate for the unit Bailey
pair.  The variables `x` and `Q` stand for `q^k` and `q^N`, respectively. -/
def certificateNumerator {R : Type*} [CommRing R] (a Q x : R) : R :=
  (x - 1) * (Q * a * x - 1)

/-- Denominator of the unit-pair certificate.  Keeping it separate from the
numerator lets the core telescope be stated over a commutative ring, before
any nonvanishing assumptions are introduced for cancellation. -/
def certificateDenominator {R : Type*} [CommRing R] (a Q x : R) : R :=
  (Q - 1) * (1 - a * x ^ 2)

/-- Numerator of the ratio between the `(k+1)`-st and `k`-th unit-pair
summands after writing `x=q^k` and `Q=q^N`. -/
def summandRatioNumerator {R : Type*} [CommRing R]
    (a q Q x : R) : R :=
  (Q - x) * (1 - a * q ^ 2 * x ^ 2) * (1 - a * x)

/-- Denominator of the same successive-summand ratio. -/
def summandRatioDenominator {R : Type*} [CommRing R]
    (a q Q x : R) : R :=
  (1 - a * x ^ 2) * (1 - q * x) * (1 - a * q * Q * x)

/-- The cleared q-Gosper identity `C(qx)R(x)-C(x)=1`.

This polynomial equality is the local mechanism behind the unit Bailey pair.
It is deliberately proved before division: later analytic applications need
nonvanishing only to recover the rational certificate, not for the algebraic
heart of the telescope. -/
theorem certificate_step_cleared {R : Type*} [CommRing R]
    (a q Q x : R) :
    certificateNumerator a Q (q * x) *
          summandRatioNumerator a q Q x *
          certificateDenominator a Q x =
      (certificateNumerator a Q x *
            certificateDenominator a Q (q * x) +
          certificateDenominator a Q x *
            certificateDenominator a Q (q * x)) *
        summandRatioDenominator a q Q x := by
  unfold certificateNumerator certificateDenominator
    summandRatioNumerator summandRatioDenominator
  ring

/-- The lower certificate numerator vanishes at `x=1`, so the telescoping
antiderivative has no lower boundary contribution. -/
@[simp] theorem certificateNumerator_one {R : Type*} [CommRing R]
    (a Q : R) : certificateNumerator a Q 1 = 0 := by
  simp [certificateNumerator]

/-- At the upper boundary `x=Q`, the certificate numerator is the negative
of its denominator.  After division this reads `C(Q)=-1`, which cancels the
last summand of the terminating Bailey sum. -/
theorem certificateNumerator_at_upper {R : Type*} [CommRing R]
    (a Q : R) :
    certificateNumerator a Q Q = -certificateDenominator a Q Q := by
  unfold certificateNumerator certificateDenominator
  ring

/-! ## Rational certificate on the regular locus -/

/-- The rational q-Gosper certificate obtained from the preceding numerator
and denominator. -/
noncomputable def certificate {R : Type*} [Field R] (a Q x : R) : R :=
  certificateNumerator a Q x / certificateDenominator a Q x

/-- The successive-summand ratio in rational form. -/
noncomputable def summandRatio {R : Type*} [Field R]
    (a q Q x : R) : R :=
  summandRatioNumerator a q Q x / summandRatioDenominator a q Q x

/-- On the regular locus, the cleared polynomial certificate becomes the
q-Gosper equation `C(qx) R(x) - C(x) = 1`.  This is the form consumed by the
finite summand telescope. -/
theorem certificate_step {R : Type*} [Field R]
    (a q Q x : R)
    (hCx : certificateDenominator a Q x ≠ 0)
    (hCqx : certificateDenominator a Q (q * x) ≠ 0)
    (hR : summandRatioDenominator a q Q x ≠ 0) :
    certificate a Q (q * x) * summandRatio a q Q x -
        certificate a Q x = 1 := by
  have hpoly := certificate_step_cleared a q Q x
  unfold certificate summandRatio
  field_simp [hCx, hCqx, hR]
  linear_combination hpoly

/-- The rational certificate has zero lower boundary whenever its denominator
is regular there. -/
theorem certificate_one {R : Type*} [Field R]
    (a Q : R) : certificate a Q 1 = 0 := by
  simp [certificate]

/-- The rational certificate equals `-1` at the upper boundary. -/
theorem certificate_at_upper {R : Type*} [Field R]
    (a Q : R) (hD : certificateDenominator a Q Q ≠ 0) :
    certificate a Q Q = -1 := by
  unfold certificate
  rw [certificateNumerator_at_upper]
  field_simp [hD]

/-! ## Abstract finite telescope -/

/-- Any finite sequence with the unit-Bailey successive-term ratio sums to
zero.  The proof accumulates the first `m` terms as `C(q^m) T_m`; the lower
boundary is zero and `C(q^N)=-1` cancels the final term.  This isolates the
summation argument from the later q-Pochhammer calculation establishing the
ratio for the actual Bailey summands. -/
theorem sum_range_succ_eq_zero_of_ratio {R : Type*} [Field R]
    (a q : R) (N : ℕ) (T : ℕ → R)
    (hstep : ∀ k, k < N →
      T (k + 1) = summandRatio a q (q ^ N) (q ^ k) * T k)
    (hC : ∀ k, k ≤ N →
      certificateDenominator a (q ^ N) (q ^ k) ≠ 0)
    (hR : ∀ k, k < N →
      summandRatioDenominator a q (q ^ N) (q ^ k) ≠ 0) :
    ∑ k ∈ Finset.range (N + 1), T k = 0 := by
  have hpartial : ∀ m, m ≤ N →
      ∑ k ∈ Finset.range m, T k =
        certificate a (q ^ N) (q ^ m) * T m := by
    intro m hm
    induction m with
    | zero => simp [certificate_one]
    | succ m ih =>
        have hmN : m < N := by omega
        have hmle : m ≤ N := Nat.le_of_lt hmN
        have hpow : q ^ (m + 1) = q * q ^ m := by
          rw [pow_succ]
          ring
        have hc := certificate_step a q (q ^ N) (q ^ m)
          (hC m hmle) (by simpa [hpow] using hC (m + 1) hm)
          (hR m hmN)
        rw [Finset.sum_range_succ, ih hmle, hstep m hmN, hpow]
        linear_combination -hc * T m
  rw [Finset.sum_range_succ, hpartial N le_rfl,
    certificate_at_upper a (q ^ N) (hC N le_rfl)]
  ring

/-! ## The classical unit-pair summand -/

/-- The standard unit-pair alpha coefficient

`(a;q)_n (1-aq^(2n)) (-1)^n q^(n choose 2) /
  ((q;q)_n (1-a))`.

The quotient presentation is used first on the generic locus `a != 1`.
Its removable value at `a=1` is treated separately when the finite telescope
is promoted to the complete Bailey pair. -/
noncomputable def classicalUnitAlpha (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch a q n * (1 - a * q ^ (2 * n)) *
      (-1 : ℂ) ^ n * q ^ Nat.choose n 2 /
    (Upstream.finiteQPoch q q n * (1 - a))

/-- Consecutive coefficients of the classical unit alpha sequence satisfy
the very-well-poised first-order recurrence.  The displayed factors are kept
cleared so that the formula records the local algebra even at zeros of
`1-aq^(2k)`; only the denominators in the definition are assumed regular. -/
theorem classicalUnitAlpha_succ_cleared (a q : ℂ) (k : ℕ)
    (ha : 1 - a ≠ 0)
    (hqk : Upstream.finiteQPoch q q k ≠ 0)
    (hqfac : 1 - q ^ (k + 1) ≠ 0) :
    classicalUnitAlpha a q (k + 1) *
          (1 - a * q ^ (2 * k)) * (1 - q ^ (k + 1)) =
      -q ^ k * (1 - a * q ^ (2 * (k + 1))) *
        (1 - a * q ^ k) * classicalUnitAlpha a q k := by
  have hchoose : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
    rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
    simp [Nat.choose_one_right, Nat.add_comm]
  have hqsucc : q * q ^ k = q ^ (k + 1) := by
    rw [pow_succ]
    ring
  unfold classicalUnitAlpha
  rw [Upstream.finiteQPoch_succ a q k,
    Upstream.finiteQPoch_succ q q k, hchoose, pow_add,
    pow_succ, hqsucc]
  field_simp [ha, hqk, hqfac]
  ring

/-- The `k`-th summand in the Bailey relation generated by the classical
unit alpha coefficient, at outer index `N`. -/
noncomputable def unitBaileySummand (a q : ℂ) (N k : ℕ) : ℂ :=
  classicalUnitAlpha a q k /
    (Upstream.finiteQPoch q q (N - k) *
      Upstream.finiteQPoch (a * q) q (N + k))

/-- Consecutive unit-Bailey summands satisfy the cleared ratio encoded by
`summandRatioNumerator` and `summandRatioDenominator`.  This is the sole
q-Pochhammer calculation needed before the abstract telescope applies. -/
theorem unitBaileySummand_succ_cleared (a q : ℂ) (N k : ℕ)
    (hk : k < N)
    (ha : 1 - a ≠ 0)
    (hqk : Upstream.finiteQPoch q q k ≠ 0)
    (hqkFac : 1 - q ^ (k + 1) ≠ 0)
    (hqLower : Upstream.finiteQPoch q q (N - (k + 1)) ≠ 0)
    (hqGap : 1 - q ^ (N - k) ≠ 0)
    (haq : Upstream.finiteQPoch (a * q) q (N + k) ≠ 0)
    (haqFac : 1 - a * q * q ^ (N + k) ≠ 0) :
    unitBaileySummand a q N (k + 1) *
        summandRatioDenominator a q (q ^ N) (q ^ k) =
      summandRatioNumerator a q (q ^ N) (q ^ k) *
        unitBaileySummand a q N k := by
  have hAlpha := classicalUnitAlpha_succ_cleared a q k ha hqk hqkFac
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hadd : N + (k + 1) = (N + k) + 1 := by omega
  have hpowGap : q ^ k * q ^ (N - k) = q ^ N := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
  have hQminus : q ^ N - q ^ k = -q ^ k * (1 - q ^ (N - k)) := by
    calc
      q ^ N - q ^ k = q ^ k * q ^ (N - k) - q ^ k := by rw [hpowGap]
      _ = -q ^ k * (1 - q ^ (N - k)) := by ring
  have hpowSub : q * q ^ (N - (k + 1)) = q ^ (N - k) := by
    rw [hsub, pow_succ]
    ring
  have hpowTwo : q ^ (2 * k) = (q ^ k) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have hpowTwoSucc : q ^ (2 * (k + 1)) = q ^ 2 * (q ^ k) ^ 2 := by
    calc
      q ^ (2 * (k + 1)) = q ^ (2 + 2 * k) := by congr 1; omega
      _ = q ^ 2 * q ^ (2 * k) := by rw [pow_add]
      _ = q ^ 2 * (q ^ k) ^ 2 := by rw [hpowTwo]
  have hpowKSucc : q ^ (k + 1) = q * q ^ k := by
    rw [pow_succ]
    ring
  have hpowNAdd : q ^ (N + k) = q ^ N * q ^ k := by
    rw [pow_add]
  have haqFac' : 1 - a * q * (q ^ N * q ^ k) ≠ 0 := by
    simpa [hpowNAdd] using haqFac
  have haqFac'' : 1 - a * q * q ^ N * q ^ k ≠ 0 := by
    convert haqFac' using 1
    ring
  rw [hpowTwo, hpowTwoSucc, hpowKSucc] at hAlpha
  unfold unitBaileySummand summandRatioNumerator summandRatioDenominator
  rw [hsub, Upstream.finiteQPoch_succ q q (N - (k + 1)),
    hadd, Upstream.finiteQPoch_succ (a * q) q (N + k),
    hpowSub, hpowNAdd, hQminus]
  field_simp [hqLower, hqGap, haq, haqFac'']
  linear_combination hAlpha

/-- On the regular locus, the cleared q-Pochhammer calculation gives the
exact successive-term ratio required by the q-Gosper telescope.  The extra
ratio-denominator hypothesis is precisely what permits the final division;
the mathematical recurrence itself is already present in the preceding
division-free theorem. -/
theorem unitBaileySummand_succ (a q : ℂ) (N k : ℕ)
    (hk : k < N)
    (ha : 1 - a ≠ 0)
    (hqk : Upstream.finiteQPoch q q k ≠ 0)
    (hqkFac : 1 - q ^ (k + 1) ≠ 0)
    (hqLower : Upstream.finiteQPoch q q (N - (k + 1)) ≠ 0)
    (hqGap : 1 - q ^ (N - k) ≠ 0)
    (haq : Upstream.finiteQPoch (a * q) q (N + k) ≠ 0)
    (haqFac : 1 - a * q * q ^ (N + k) ≠ 0)
    (hRatio : summandRatioDenominator a q (q ^ N) (q ^ k) ≠ 0) :
    unitBaileySummand a q N (k + 1) =
      summandRatio a q (q ^ N) (q ^ k) *
        unitBaileySummand a q N k := by
  have hcleared := unitBaileySummand_succ_cleared a q N k hk ha hqk
    hqkFac hqLower hqGap haq haqFac
  unfold summandRatio
  field_simp [hRatio]
  linear_combination hcleared

/-! ## The unit Bailey relation on the generic locus -/

/-- The natural regular locus for the elementary unit-pair proof through
level `N`.  The factor conditions exclude roots of unity and zeros of
`1-aq^m`; the two finite-product conditions expose exactly the quotient
denominators used by the Bailey relation.  This is the same generic locus
required by the finite Bailey transform, rather than an assumption of the
summation conclusion. -/
def UnitPairRegular (a q : ℂ) (N : ℕ) : Prop :=
  1 - a ≠ 0 ∧
  (∀ m, 1 ≤ m → m ≤ N → 1 - q ^ m ≠ 0) ∧
  (∀ m, m ≤ 2 * N → 1 - a * q ^ m ≠ 0) ∧
  (∀ m, m ≤ N → Upstream.finiteQPoch q q m ≠ 0) ∧
  (∀ m, m ≤ 2 * N →
    Upstream.finiteQPoch (a * q) q m ≠ 0)

/-- The beta sequence paired with the classical unit alpha sequence: it is
one at the origin and zero at every positive index. -/
def classicalUnitBeta (n : ℕ) : ℂ :=
  if n = 0 then 1 else 0

/-- At outer index zero, the defining unit-pair sum consists only of the
zeroth alpha coefficient and equals one. -/
theorem sum_unitBaileySummand_zero (a q : ℂ) (ha : 1 - a ≠ 0) :
    ∑ k ∈ Finset.range (0 + 1), unitBaileySummand a q 0 k = 1 := by
  simp [unitBaileySummand, classicalUnitAlpha, ha]

/-- For every positive outer index on the generic locus, the defining
Bailey sum of the classical unit alpha sequence vanishes.  The proof feeds
the exact q-Pochhammer recurrence into the abstract q-Gosper telescope; all
boundary and division conditions are discharged from `UnitPairRegular`. -/
theorem sum_unitBaileySummand_eq_zero (a q : ℂ) (N n : ℕ)
    (hreg : UnitPairRegular a q N) (hn : n ≤ N) (hn0 : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), unitBaileySummand a q n k = 0 := by
  rcases hreg with ⟨ha, hq, haPow, hqPoch, haqPoch⟩
  apply sum_range_succ_eq_zero_of_ratio a q n
  · intro k hk
    have hkN : k ≤ N := (Nat.le_of_lt hk).trans hn
    have hk1N : k + 1 ≤ N := (Nat.succ_le_of_lt hk).trans hn
    have hnGapPos : 1 ≤ n - k := by omega
    have hnGapN : n - k ≤ N := (Nat.sub_le n k).trans hn
    have hnkN : n + k ≤ 2 * N := by omega
    have hnk1N : n + k + 1 ≤ 2 * N := by omega
    have hqkFac : 1 - q ^ (k + 1) ≠ 0 := hq (k + 1) (by omega) hk1N
    have haqFac : 1 - a * q * q ^ (n + k) ≠ 0 := by
      convert haPow (n + k + 1) hnk1N using 1
      rw [pow_succ]
      ring
    have haEven : 1 - a * (q ^ k) ^ 2 ≠ 0 := by
      convert haPow (k * 2) (by omega) using 1
      rw [pow_mul]
    have hqSucc : 1 - q * q ^ k ≠ 0 := by
      convert hqkFac using 1
      rw [pow_succ]
      ring
    have haqTotal : 1 - a * q * q ^ n * q ^ k ≠ 0 := by
      convert haqFac using 1
      rw [pow_add]
      ring
    have hRatio :
        summandRatioDenominator a q (q ^ n) (q ^ k) ≠ 0 := by
      unfold summandRatioDenominator
      exact mul_ne_zero (mul_ne_zero haEven hqSucc) haqTotal
    exact unitBaileySummand_succ a q n k hk ha
      (hqPoch k hkN) hqkFac
      (hqPoch (n - (k + 1)) (by omega))
      (hq (n - k) hnGapPos hnGapN)
      (haqPoch (n + k) hnkN) haqFac hRatio
  · intro k hk
    unfold certificateDenominator
    apply mul_ne_zero
    · exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hq n hn0 hn)))
    · convert haPow (k * 2) (by omega) using 1
      rw [pow_mul]
  · intro k hk
    unfold summandRatioDenominator
    apply mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · convert haPow (k * 2) (by omega) using 1
      rw [pow_mul]
    · convert hq (k + 1) (by omega) (by omega) using 1
      rw [pow_succ]
      ring
    · convert haPow (n + k + 1) (by omega) using 1
      rw [pow_succ, pow_add]
      ring

/-- The summand used in the elementary telescope is definitionally the
summand in the audited upstream Bailey-pair interface.  Naming the bridge
keeps later finite-transform proofs independent of either implementation's
notation. -/
theorem unitBaileySummand_eq_upstreamTerm (a q : ℂ) (N k : ℕ) :
    unitBaileySummand a q N k =
      Upstream.Bailey.Term a q (classicalUnitAlpha a q) N k :=
  by
    unfold unitBaileySummand Upstream.Bailey.Term
      RNotesQseries.PartII.Ch09.BaileyTerm
    change classicalUnitAlpha a q k /
        (RNotesQseries.qPoch q q (N - k) *
          RNotesQseries.qPoch (a * q) q (N + k)) = _
    rw [RNotesQseries.qPoch_q_eq_qPochhammer]

/-- The classical unit alpha and delta beta sequences form a Bailey pair up
to `N` on the generic locus.  Positive components are the q-Gosper telescope
proved above; the zeroth component is the single normalized summand.  This
is the terminating `6phi5` seed needed for the two-step derivation of
Watson's transformation. -/
theorem classicalUnitPair_upTo (a q : ℂ) (N : ℕ)
    (hreg : UnitPairRegular a q N) :
    Upstream.Bailey.IsPairUpTo a q (classicalUnitAlpha a q)
      classicalUnitBeta N := by
  intro n hn
  rw [RNotesQseries.PartII.Ch09.BaileyBeta_eq_sum]
  simp_rw [← unitBaileySummand_eq_upstreamTerm]
  by_cases hn0 : n = 0
  · subst n
    rw [classicalUnitBeta]
    simp only [if_pos]
    exact (sum_unitBaileySummand_zero a q hreg.1).symm
  · rw [classicalUnitBeta, if_neg hn0]
    exact (sum_unitBaileySummand_eq_zero a q N n hreg hn
      (Nat.pos_of_ne_zero hn0)).symm

end RNotes.Foundation.BaileyUnitPair


