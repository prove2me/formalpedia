-- Prove2me | Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6
-- name    : RNotes_PartII_Chapter01_Entry_1_7_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:27:02.042648+00:00
-- url     : https://prove2.me/theorems/24b9c861-8e87-5884-bdaa-521e466670fc
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_6
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_6 of the rnote repository at 163a232e.

import Definitions.hex_8a.hex_40.Def_RNotes_PartII_Chapter01_Entry_1_7_5

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.6

Entry 1.7.6, notebook page 35 and printed page 33, states

    sum n>=0 (-q;q^2)_n q^((n+1)(n+2)/2) /
        ((q;q)_n (q;q^2)_(n+1)) = q f(-q,-q^7) / phi(-q).

The book first takes the homogeneous endpoint `b = 0` in the `h = 2`
Heine transformation.  We realize that endpoint directly as an absolutely
summable double series, so the intermediate quotient `(c/b;q)_n` is never
formed at zero.

For the auxiliary identity

    (q;q)_infinity * sum n>=0 q^n/(q;q)_(2n+1) = f(q,q^7),

the printed proof introduces a square root and invokes Jacobi's product
three times.  Here the square root is used only to project the q-binomial
series onto its odd coefficients.  The resulting difference of two theta
series is then reduced to `f(q,q^7)` by a direct odd-index reindexing.  This
isolates the elementary parity mechanism and avoids the three product
expansions in the source proof.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_6

open RNotes
open scoped Topology

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left of Entry 1.7.6. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
      q ^ RNotesQseries.triangular (n + 1) /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))

/-- The series printed on the left of Entry 1.7.6. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.6 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    q * ramanujanTheta (-q) (-q ^ 7) / Entry_1_4_9.phiNeg q

/-! ## The auxiliary odd-denominator series -/

/-- The summand on the left of equation (1.7.14). -/
noncomputable def oddDenominatorTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / RNotes.Upstream.finiteQPoch q q (2 * n + 1)

/-- The series on the left of equation (1.7.14). -/
noncomputable def oddDenominatorSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, oddDenominatorTerm q n

/-! ## An elementary odd-index theta projection -/

/-- Twice the second binomial coefficient plus the index is its square. -/
theorem two_choose_add_eq_sq (n : ℕ) :
    2 * Nat.choose n 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.choose_two_succ]
      calc
        2 * (Nat.choose n 2 + n) + (n + 1) =
            (2 * Nat.choose n 2 + n) + (2 * n + 1) := by omega
        _ = n ^ 2 + (2 * n + 1) := by rw [ih]
        _ = (n + 1) ^ 2 := by ring

/-- The triangular exponent at an odd index. -/
theorem choose_odd (n : ℕ) :
    Nat.choose (2 * n + 1) 2 = n * (2 * n + 1) := by
  have h := two_choose_add_eq_sq (2 * n + 1)
  nlinarith

/-- Exponent identity for a positive odd theta index. -/
theorem positive_odd_exponent (n : ℕ) :
    n + 2 * Nat.choose (2 * n + 1) 2 =
      7 * n + 8 * Nat.choose n 2 := by
  rw [choose_odd]
  have h := two_choose_add_eq_sq n
  nlinarith

/-- Exponent identity for a negative odd theta index. -/
theorem negative_odd_exponent (n : ℕ) :
    1 + 3 * n + 2 * Nat.choose (2 * n + 1) 2 =
      (n + 1) + 8 * Nat.choose (n + 1) 2 := by
  rw [choose_odd, RNotes.choose_two_succ]
  have h := two_choose_add_eq_sq n
  nlinarith

/-- Integers parametrize the odd integers by `n -> 2n+1`. -/
noncomputable def oddIntEquiv : ℤ ≃ {k : ℤ // Odd k} :=
  Equiv.ofBijective
    (fun n : ℤ =>
      (⟨2 * n + 1, ⟨n, rfl⟩⟩ : {k : ℤ // Odd k}))
    ⟨by
      intro m n h
      have hval := congrArg Subtype.val h
      dsimp at hval
      omega,
    by
      rintro ⟨k, ⟨n, hn⟩⟩
      refine ⟨n, ?_⟩
      apply Subtype.ext
      exact hn.symm⟩

/-- A square root of a point in the open unit disk is again in that disk. -/
theorem sqrt_norm_lt_one (q z : ℂ) (hq : chapterDomain q)
    (hz : z ^ 2 = q) : ‖z‖ < 1 := by
  change ‖q‖ < 1 at hq
  have hsquare : ‖z‖ ^ 2 = ‖q‖ := by
    rw [← norm_pow, hz]
  by_contra hnot
  have hz1 : 1 ≤ ‖z‖ := le_of_not_gt hnot
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-- At the odd index `2n+1`, the square-root theta term is `z` times the
term of `f(q,q^7)` at the reindexed integer `-n`. -/
theorem thetaTerm_odd (q z : ℂ) (hz : z ^ 2 = q) (n : ℤ) :
    ramanujanThetaTerm z (z * q) (2 * n + 1) =
      z * ramanujanThetaTerm q (q ^ 7) (-n) := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm z (z * q) ((2 * n + 1 : ℕ) : ℤ) =
        z * ramanujanThetaTerm q (q ^ 7) (-(n : ℤ))
      rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm
      rw [show z * (z * q) = q ^ 2 by
            calc
              z * (z * q) = z ^ 2 * q := by ring
              _ = q ^ 2 := by rw [hz]; ring,
        show q * q ^ 7 = q ^ 8 by ring,
        pow_add z (2 * n) 1, pow_mul z 2 n, hz,
        ← pow_mul q 2 (Nat.choose (2 * n + 1) 2),
        ← pow_mul q 7 n, ← pow_mul q 8 (Nat.choose n 2)]
      simp only [pow_one]
      calc
        q ^ n * z * q ^ (2 * Nat.choose (2 * n + 1) 2) =
            z * (q ^ n * q ^ (2 * Nat.choose (2 * n + 1) 2)) := by ring
        _ = z * q ^ (n + 2 * Nat.choose (2 * n + 1) 2) := by
          rw [pow_add]
        _ = z * q ^ (7 * n + 8 * Nat.choose n 2) := by
          rw [positive_odd_exponent]
        _ = z * (q ^ (7 * n) * q ^ (8 * Nat.choose n 2)) := by
          rw [pow_add]
  | negSucc n =>
      change ramanujanThetaTerm z (z * q) (-((2 * n + 1 : ℕ) : ℤ)) =
        z * ramanujanThetaTerm q (q ^ 7) ((n + 1 : ℕ) : ℤ)
      rw [ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_natCast]
      unfold thetaNatTerm
      rw [show z * (z * q) = q ^ 2 by
            calc
              z * (z * q) = z ^ 2 * q := by ring
              _ = q ^ 2 := by rw [hz]; ring,
        show q * q ^ 7 = q ^ 8 by ring,
        pow_add (z * q) (2 * n) 1,
        pow_mul (z * q) 2 n,
        show (z * q) ^ 2 = q ^ 3 by rw [mul_pow, hz]; ring,
        ← pow_mul q 3 n,
        ← pow_mul q 2 (Nat.choose (2 * n + 1) 2),
        ← pow_mul q 8 (Nat.choose (n + 1) 2)]
      simp only [pow_one]
      calc
        q ^ (3 * n) * (z * q) *
              q ^ (2 * Nat.choose (2 * n + 1) 2) =
            z * q ^ (1 + 3 * n +
              2 * Nat.choose (2 * n + 1) 2) := by
          rw [show q ^ (1 + 3 * n + 2 * Nat.choose (2 * n + 1) 2) =
              q ^ (3 * n) * q *
                q ^ (2 * Nat.choose (2 * n + 1) 2) by
            rw [show 1 + 3 * n + 2 * Nat.choose (2 * n + 1) 2 =
                3 * n + 1 + 2 * Nat.choose (2 * n + 1) 2 by omega,
              pow_add, pow_add]
            simp]
          ring
        _ = z * q ^ ((n + 1) + 8 * Nat.choose (n + 1) 2) := by
          rw [negative_odd_exponent]
        _ = z * (q ^ (n + 1) *
              q ^ (8 * Nat.choose (n + 1) 2)) := by
          rw [pow_add]

/-- Simultaneously negating the two parameters negates every odd-indexed
theta term. -/
theorem thetaTerm_neg_odd (q z : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-z) (-z * q) (2 * n + 1) =
      -ramanujanThetaTerm z (z * q) (2 * n + 1) := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm (-z) (-z * q) ((2 * n + 1 : ℕ) : ℤ) =
        -ramanujanThetaTerm z (z * q) ((2 * n + 1 : ℕ) : ℤ)
      rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_natCast]
      unfold thetaNatTerm
      rw [show (-z) * (-z * q) = z * (z * q) by ring]
      rw [(by simp : Odd (2 * n + 1)).neg_pow]
      ring
  | negSucc n =>
      change ramanujanThetaTerm (-z) (-z * q)
          (-((2 * n + 1 : ℕ) : ℤ)) =
        -ramanujanThetaTerm z (z * q) (-((2 * n + 1 : ℕ) : ℤ))
      rw [ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm
      rw [show (-z) * (-z * q) = z * (z * q) by ring,
        show -z * q = -(z * q) by ring]
      rw [(by simp : Odd (2 * n + 1)).neg_pow]
      ring

/-- Simultaneously negating the two parameters leaves every even-indexed
theta term unchanged. -/
theorem thetaTerm_neg_even (q z : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-z) (-z * q) (2 * n) =
      ramanujanThetaTerm z (z * q) (2 * n) := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm (-z) (-z * q) ((2 * n : ℕ) : ℤ) =
        ramanujanThetaTerm z (z * q) ((2 * n : ℕ) : ℤ)
      rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_natCast]
      unfold thetaNatTerm
      rw [show (-z) * (-z * q) = z * (z * q) by ring]
      rw [(by simp : Even (2 * n)).neg_pow]
  | negSucc n =>
      change ramanujanThetaTerm (-z) (-z * q)
          (-((2 * (n + 1) : ℕ) : ℤ)) =
        ramanujanThetaTerm z (z * q) (-((2 * (n + 1) : ℕ) : ℤ))
      rw [ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm
      rw [show (-z) * (-z * q) = z * (z * q) by ring,
        show -z * q = -(z * q) by ring]
      rw [(by simp : Even (2 * (n + 1))).neg_pow]

/-- Direct parity projection of the two square-root theta series.  This is
the elementary replacement for the last two Jacobi-product applications in
the printed proof of (1.7.14). -/
theorem theta_odd_projection (q z : ℂ) (hq : chapterDomain q)
    (hz : z ^ 2 = q) :
    ramanujanTheta z (z * q) - ramanujanTheta (-z) (-z * q) =
      2 * z * ramanujanTheta q (q ^ 7) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfirst : ThetaSummable z (z * q) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show z * (z * q) = q ^ 2 by
      calc
        z * (z * q) = z ^ 2 * q := by ring
        _ = q ^ 2 := by rw [hz]; ring]
    exact hq2
  have hsecond : ThetaSummable (-z) (-z * q) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show (-z) * (-z * q) = q ^ 2 by
      rw [show (-z) * (-z * q) = z * (z * q) by ring,
        show z * (z * q) = z ^ 2 * q by ring, hz]
      ring]
    exact hq2
  have htarget : ThetaSummable q (q ^ 7) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show q * q ^ 7 = q ^ 8 by ring] using hq8
  let f : ℤ → ℂ := fun k =>
    ramanujanThetaTerm z (z * q) k -
      ramanujanThetaTerm (-z) (-z * q) k
  have hf : Summable f := by
    exact hfirst.sub hsecond
  let oddSet : Set ℤ := {k | Odd k}
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl oddSet
  have hodd :
      (∑' k : oddSet, f k) =
        2 * z * ramanujanTheta q (q ^ 7) := by
    calc
      (∑' k : oddSet, f k) =
          ∑' n : ℤ, f (2 * n + 1) := by
        first | exact (oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm
              | (have hsimpa_aux := (oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm; simp [oddSet] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm; simp [oddSet] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta oddSet; simpa [oddSet] using (oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm)
              | simpa [oddSet] using (oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm
      _ = ∑' n : ℤ,
          (2 * z) * ramanujanThetaTerm q (q ^ 7) (-n) := by
        apply tsum_congr
        intro n
        dsimp [f]
        rw [thetaTerm_neg_odd q z n, thetaTerm_odd q z hz n]
        ring
      _ = (2 * z) * ∑' n : ℤ,
          ramanujanThetaTerm q (q ^ 7) (-n) := by
        rw [tsum_mul_left]
      _ = 2 * z * ramanujanTheta q (q ^ 7) := by
        rw [ramanujanTheta]
        congr 1
        exact (Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm q (q ^ 7))
  have heven :
      (∑' k : {k : ℤ // k ∈ oddSetᶜ}, f k) = 0 := by
    have hterm : ∀ k : {k : ℤ // k ∈ oddSetᶜ}, f k = 0 := by
      rintro ⟨k, hk⟩
      have hnotOdd : ¬Odd k := by
        simpa [oddSet] using hk
      rcases Int.even_or_odd k with ⟨n, hn⟩ | hodd'
      · have hkform : k = 2 * n := by omega
        dsimp [f]
        rw [hkform, thetaTerm_neg_even]
        ring
      · exact (hnotOdd hodd').elim
    calc
      (∑' k : {k : ℤ // k ∈ oddSetᶜ}, f k) =
          ∑' _k : {k : ℤ // k ∈ oddSetᶜ}, (0 : ℂ) :=
        tsum_congr hterm
      _ = 0 := tsum_zero
  rw [hodd, heven, add_zero] at hsplit
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm z (z * q) n) -
          ∑' n : ℤ, ramanujanThetaTerm (-z) (-z * q) n =
        ∑' n : ℤ, f n := (hfirst.tsum_sub hsecond).symm
    _ = 2 * z * ramanujanTheta q (q ^ 7) := hsplit.symm

/-! ## Equation (1.7.14) from q-binomial parity -/

/-- A zero-parameter q-binomial term is the reciprocal Euler coefficient. -/
theorem qBinomialTerm_zero (q z : ℂ) (n : ℕ) :
    qBinomialTerm 0 q z n =
      z ^ n / RNotes.Upstream.finiteQPoch q q n := by
  unfold qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The odd q-binomial coefficient becomes the summand in (1.7.14). -/
theorem qBinomialTerm_zero_odd (q z : ℂ) (hz : z ^ 2 = q) (n : ℕ) :
    qBinomialTerm 0 q z (2 * n + 1) =
      z * oddDenominatorTerm q n := by
  rw [qBinomialTerm_zero]
  unfold oddDenominatorTerm
  rw [pow_add z (2 * n) 1, pow_mul z 2 n, hz]
  ring

/-- Negating the q-binomial argument fixes its even terms. -/
theorem qBinomialTerm_zero_neg_even (q z : ℂ) (n : ℕ) :
    qBinomialTerm 0 q (-z) (2 * n) =
      qBinomialTerm 0 q z (2 * n) := by
  rw [qBinomialTerm_zero, qBinomialTerm_zero]
  rw [(by simp : Even (2 * n)).neg_pow]

/-- Negating the q-binomial argument negates its odd terms. -/
theorem qBinomialTerm_zero_neg_odd (q z : ℂ) (n : ℕ) :
    qBinomialTerm 0 q (-z) (2 * n + 1) =
      -qBinomialTerm 0 q z (2 * n + 1) := by
  rw [qBinomialTerm_zero, qBinomialTerm_zero]
  rw [(by simp : Odd (2 * n + 1)).neg_pow]
  ring

/-- Odd-coefficient projection of the q-binomial series. -/
theorem qBinomial_odd_projection (q z : ℂ) (hq : chapterDomain q)
    (hz : z ^ 2 = q) :
    qBinomialSeries 0 q z - qBinomialSeries 0 q (-z) =
      2 * z * oddDenominatorSeries q := by
  have hzlt := sqrt_norm_lt_one q z hq hz
  have hsz := qBinomialSeries_summable 0 q z hq hzlt
  have hsn := qBinomialSeries_summable 0 q (-z) hq (by simpa using hzlt)
  have hze : Summable (fun n : ℕ => qBinomialTerm 0 q z (2 * n)) :=
    hsz.comp_injective (fun _ _ h => by omega)
  have hzo : Summable (fun n : ℕ => qBinomialTerm 0 q z (2 * n + 1)) :=
    hsz.comp_injective (fun _ _ h => by omega)
  have hne : Summable (fun n : ℕ => qBinomialTerm 0 q (-z) (2 * n)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hno : Summable (fun n : ℕ => qBinomialTerm 0 q (-z) (2 * n + 1)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hzsplit := tsum_even_add_odd (f := qBinomialTerm 0 q z) hze hzo
  have hnsplit := tsum_even_add_odd (f := qBinomialTerm 0 q (-z)) hne hno
  rw [qBinomialSeries, qBinomialSeries, ← hzsplit, ← hnsplit]
  have heqEven :
      (∑' n : ℕ, qBinomialTerm 0 q (-z) (2 * n)) =
        ∑' n : ℕ, qBinomialTerm 0 q z (2 * n) := by
    exact tsum_congr (qBinomialTerm_zero_neg_even q z)
  have heqOdd :
      (∑' n : ℕ, qBinomialTerm 0 q (-z) (2 * n + 1)) =
        -(∑' n : ℕ, qBinomialTerm 0 q z (2 * n + 1)) := by
    calc
      (∑' n : ℕ, qBinomialTerm 0 q (-z) (2 * n + 1)) =
          ∑' n : ℕ, -qBinomialTerm 0 q z (2 * n + 1) := by
        exact tsum_congr (qBinomialTerm_zero_neg_odd q z)
      _ = -(∑' n : ℕ, qBinomialTerm 0 q z (2 * n + 1)) := by
        rw [tsum_neg]
  have hoddSeries :
      (∑' n : ℕ, qBinomialTerm 0 q z (2 * n + 1)) =
        z * oddDenominatorSeries q := by
    rw [oddDenominatorSeries, ← tsum_mul_left]
    exact tsum_congr (qBinomialTerm_zero_odd q z hz)
  rw [heqEven, heqOdd, hoddSeries]
  ring

/-- Multiplying the zero-parameter q-binomial series by `(q;q)_infinity`
produces the square-root theta series. -/
theorem euler_mul_qBinomial_eq_theta (q z : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) (hz : z ^ 2 = q) :
    qPochhammerInfinity q q * qBinomialSeries 0 q z =
      ramanujanTheta z (z * q) := by
  have hz0 : z ≠ 0 := by
    intro hzero
    apply hq0
    simpa [hzero] using hz.symm
  have hzq0 : z * q ≠ 0 := mul_ne_zero hz0 hq0
  have hzlt := sqrt_norm_lt_one q z hq hz
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hmul : ‖z * (z * q)‖ < 1 := by
    rw [show z * (z * q) = q ^ 2 by
      calc
        z * (z * q) = z ^ 2 * q := by ring
        _ = q ^ 2 := by rw [hz]; ring]
    exact hq2
  have htheta := ramanujanTheta_eq_thetaProduct
    z (z * q) hz0 hzq0 hmul
  have hnegSplit := qPochhammerInfinity_even_odd (-z) q hq
  have hsign := qPochhammerInfinity_mul_neg z q hq
  have hqSplit := qPochhammerInfinity_even_odd q q hq
  have hnegSplit' :
      qPochhammerInfinity (-z) q =
        qPochhammerInfinity (-z) (q ^ 2) *
          qPochhammerInfinity (-(z * q)) (q ^ 2) := by
    convert hnegSplit using 1 <;> (try rfl)
    all_goals ring_nf
  have hsign' :
      qPochhammerInfinity z q * qPochhammerInfinity (-z) q =
        qPochhammerInfinity q (q ^ 2) := by
    convert hsign using 1 <;> (try rfl)
    rw [hz]
  have hqSplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hqSplit
  have hproduct :
      qPochhammerInfinity z q * ramanujanTheta z (z * q) =
        qPochhammerInfinity q q := by
    rw [htheta, ramanujanThetaProduct]
    rw [show z * (z * q) = q ^ 2 by
      calc
        z * (z * q) = z ^ 2 * q := by ring
        _ = q ^ 2 := by rw [hz]; ring]
    calc
      qPochhammerInfinity z q *
            (qPochhammerInfinity (-z) (q ^ 2) *
              qPochhammerInfinity (-(z * q)) (q ^ 2) *
                qPochhammerInfinity (q ^ 2) (q ^ 2)) =
          (qPochhammerInfinity z q *
            qPochhammerInfinity (-z) q) *
              qPochhammerInfinity (q ^ 2) (q ^ 2) := by
        rw [hnegSplit']
        ring
      _ = qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by rw [hsign']
      _ = qPochhammerInfinity q q := hqSplit'.symm
  have hbinomial := qBinomialTheorem_crossMultiplied 0 q z hq hzlt
  have hzero : qPochhammerInfinity (0 * z) q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hbinomial
  have hzProduct : qPochhammerInfinity z q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one z q hzlt hq
  apply mul_left_cancel₀ hzProduct
  calc
    qPochhammerInfinity z q *
          (qPochhammerInfinity q q * qBinomialSeries 0 q z) =
        qPochhammerInfinity q q *
          (qPochhammerInfinity z q * qBinomialSeries 0 q z) := by ring
    _ = qPochhammerInfinity q q := by rw [hbinomial]; ring
    _ = qPochhammerInfinity z q * ramanujanTheta z (z * q) :=
      hproduct.symm

/-- Equation (1.7.14), proved by q-binomial odd projection and direct theta
reindexing. -/
theorem oddDenominatorIdentity (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q q * oddDenominatorSeries q =
      ramanujanTheta q (q ^ 7) := by
  by_cases hq0 : q = 0
  · subst q
    have hseries : oddDenominatorSeries 0 = 1 := by
      rw [oddDenominatorSeries, tsum_eq_single 0]
      · simp [oddDenominatorTerm]
      · intro n hn
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [oddDenominatorTerm, Nat.ne_of_gt hnpos]
    rw [hseries]
    rw [show (0 : ℂ) ^ 7 = 0 by norm_num]
    rw [ramanujanTheta_right_zero]
    simp [qPochhammerInfinity, qPochhammerFactor]
  · rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨z, hz⟩
    have hz' : z ^ 2 = q := by simpa using hz
    have hz0 : z ≠ 0 := by
      intro hzero
      apply hq0
      simpa [hzero] using hz'.symm
    have hbin := qBinomial_odd_projection q z hq hz'
    have htheta := theta_odd_projection q z hq hz'
    have hplus := euler_mul_qBinomial_eq_theta q z hq hq0 hz'
    have hminus := euler_mul_qBinomial_eq_theta q (-z) hq hq0 (by
      simpa using hz')
    have hscaled :
        qPochhammerInfinity q q *
            (qBinomialSeries 0 q z - qBinomialSeries 0 q (-z)) =
          ramanujanTheta z (z * q) -
            ramanujanTheta (-z) (-z * q) := by
      calc
        qPochhammerInfinity q q *
              (qBinomialSeries 0 q z - qBinomialSeries 0 q (-z)) =
            qPochhammerInfinity q q * qBinomialSeries 0 q z -
              qPochhammerInfinity q q * qBinomialSeries 0 q (-z) := by ring
        _ = ramanujanTheta z (z * q) -
              ramanujanTheta (-z) ((-z) * q) := by rw [hplus, hminus]
        _ = ramanujanTheta z (z * q) -
              ramanujanTheta (-z) (-z * q) := by ring
    rw [hbin, htheta] at hscaled
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hz0)
    calc
      (2 * z) *
            (qPochhammerInfinity q q * oddDenominatorSeries q) =
          qPochhammerInfinity q q *
            (2 * z * oddDenominatorSeries q) := by ring
      _ = 2 * z * ramanujanTheta q (q ^ 7) := hscaled

/-! ## The homogeneous `b = 0` endpoint of Heine's transformation -/

/-- The endpoint kernel for `a=c=-q^2` and `t=-q`. -/
noncomputable def endpointDoubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
    Entry_1_4_6.eulerParameterTerm q q m * (q ^ 2) ^ (n * m)

/-- The transformed product-tail summand at the homogeneous endpoint. -/
noncomputable def endpointTerm (q : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m *
      Entry_1_4_6.eulerParameterTerm q q m *
        qPochhammerInfinity (q ^ 3 * (q ^ 2) ^ m) (q ^ 2)

/-- The transformed product-tail series at the homogeneous endpoint. -/
noncomputable def endpointSeries (q : ℂ) : ℂ :=
  ∑' m : ℕ, endpointTerm q m

/-- Absolute convergence of the endpoint double series. -/
theorem endpointDoubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (endpointDoubleTerm q)) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hfirst := qBinomialSeries_summable
    (-q ^ 2) (q ^ 2) (-q) hq2 (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
  have hsecond := Entry_1_4_8.eulerParameterSeries_summable q q hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm (-q ^ 2) (q ^ 2) (-q) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q q p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, endpointDoubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (norm_nonneg (qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q q m))))

/-- The mixed factor can be absorbed into the Euler parameter along rows. -/
theorem endpointDoubleTerm_eq_row (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
        Entry_1_4_6.eulerParameterTerm q
          (q * (q ^ 2) ^ n) m := by
  unfold endpointDoubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, pow_mul]
  ring

/-- Euler's product evaluates one row. -/
theorem endpointRow_eq (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, endpointDoubleTerm q n m) =
      qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
        qPochhammerInfinity (-q ^ 2 * (q ^ 2) ^ n) q := by
  calc
    (∑' m : ℕ, endpointDoubleTerm q n m) =
        ∑' m : ℕ,
          qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
            Entry_1_4_6.eulerParameterTerm q
              (q * (q ^ 2) ^ n) m :=
      tsum_congr (endpointDoubleTerm_eq_row q n)
    _ = qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
          Entry_1_4_6.eulerParameterSeries q
            (q * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
          qPochhammerInfinity (-q ^ 2 * (q ^ 2) ^ n) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (q * (q ^ 2) ^ n) hq]
      congr 2
      ring

/-- The odd alternating finite product used in the row normalization. -/
theorem finiteAlternating_odd (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-q) (-q) (2 * n + 1) =
      (1 + q) * RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n := by
  have heven := Entry_1_4_6.finitePoch_even_odd (-q) (-q) n
  have heven' :
      RNotes.Upstream.finiteQPoch (-q) (-q) (2 * n) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
    convert heven using 1 <;> (try rfl)
    all_goals ring_nf
  have hinitial := finiteQPoch_add (-q) (q ^ 2) 1 n
  have hpow : (-q) ^ (2 * n) = (q ^ 2) ^ n := by
    rw [pow_mul]
    ring_nf
  have hinitial' :
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) =
        (1 + q) *
          RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n := by
    calc
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) =
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (1 + n) := by
        congr 1
        omega
      _ = RNotes.Upstream.finiteQPoch (-q) (q ^ 2) 1 *
          RNotes.Upstream.finiteQPoch
            ((-q) * (q ^ 2) ^ 1) (q ^ 2) n := hinitial
      _ = (1 + q) *
          RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n := by
        simp only [RNotes.Upstream.finiteQPoch_succ,
          RNotes.Upstream.finiteQPoch_zero, pow_zero, mul_one, pow_one,
          one_mul]
        congr 2 <;> ring_nf
  have hstep :
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          (1 + q * (q ^ 2) ^ n) := by
    rw [RNotes.Upstream.finiteQPoch_succ]
    ring
  rw [RNotes.Upstream.finiteQPoch_succ, heven', hpow]
  calc
    (RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
          (1 - -q * (q ^ 2) ^ n) =
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          (RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
            (1 + q * (q ^ 2) ^ n)) := by ring
    _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) := by
      rw [hstep]
    _ = (1 + q) * RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n := by
      rw [hinitial']
      ring

/-- Each row is the global `(-q^2;q)_infinity` product times the
odd-denominator summand, with the initial `1+q` factor restored. -/
theorem endpointRow_eq_oddDenominatorTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, endpointDoubleTerm q n m) =
      qPochhammerInfinity (-q ^ 2) q * (1 + q) *
        oddDenominatorTerm (-q) n := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-q ^ 2) q hq (2 * n)
  have hfinite := Entry_1_4_6.finitePoch_even_odd (-q ^ 2) q n
  have hfinite' :
      RNotes.Upstream.finiteQPoch (-q ^ 2) q (2 * n) =
        RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n := by
    convert hfinite using 1 <;> (try rfl)
    all_goals ring_nf
  have htail : -q ^ 2 * (q ^ 2) ^ n = -q ^ 2 * q ^ (2 * n) := by
    rw [pow_mul]
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hAlt :
      RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n ≠ 0 :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q ^ 3) (q ^ 2)
      (by
        rw [norm_neg, norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
      hq2 n
  have hOdd := finiteAlternating_odd q n
  have hplus := Entry_1_4_15.one_add_q_ne_zero q hq
  rw [endpointRow_eq q n hq, hsplit]
  unfold qBinomialTerm qBinomialCoefficient oddDenominatorTerm
  rw [hfinite', htail, hOdd]
  field_simp [hEuler, hAlt, hplus]

/-- The mixed factor can instead be absorbed into the q-binomial argument
along columns. -/
theorem endpointDoubleTerm_eq_column (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q q m *
        qBinomialTerm (-q ^ 2) (q ^ 2)
          ((-q) * (q ^ 2) ^ m) n := by
  unfold endpointDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The q-binomial theorem evaluates one column after multiplication by
`(-q;q^2)_infinity`. -/
theorem endpointColumn_eq (q : ℂ) (m : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) (q ^ 2) *
        (∑' n : ℕ, endpointDoubleTerm q n m) =
      endpointTerm q m := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have harg : ‖(-q) * (q ^ 2) ^ m‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow]
    have hp : ‖q ^ 2‖ ^ m ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
    calc
      ‖q‖ * ‖q ^ 2‖ ^ m ≤ ‖q‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg q)
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hseries := qBinomialTheorem_crossMultiplied
    (-q ^ 2) (q ^ 2) ((-q) * (q ^ 2) ^ m) hq2 harg
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-q) (q ^ 2) hq2 m
  calc
    qPochhammerInfinity (-q) (q ^ 2) *
          (∑' n : ℕ, endpointDoubleTerm q n m) =
        qPochhammerInfinity (-q) (q ^ 2) *
          (Entry_1_4_6.eulerParameterTerm q q m *
            qBinomialSeries (-q ^ 2) (q ^ 2)
              ((-q) * (q ^ 2) ^ m)) := by
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      exact tsum_congr fun n => endpointDoubleTerm_eq_column q n m
    _ = endpointTerm q m := by
      rw [hsplit]
      unfold endpointTerm
      have hseries' :
          qPochhammerInfinity ((-q) * (q ^ 2) ^ m) (q ^ 2) *
              qBinomialSeries (-q ^ 2) (q ^ 2)
                ((-q) * (q ^ 2) ^ m) =
            qPochhammerInfinity (q ^ 3 * (q ^ 2) ^ m) (q ^ 2) := by
        convert hseries using 1 <;> (try rfl)
        all_goals ring_nf
      rw [show RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m *
              qPochhammerInfinity ((-q) * (q ^ 2) ^ m) (q ^ 2) *
              (Entry_1_4_6.eulerParameterTerm q q m *
                qBinomialSeries (-q ^ 2) (q ^ 2)
                  ((-q) * (q ^ 2) ^ m)) =
            RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m *
              Entry_1_4_6.eulerParameterTerm q q m *
              (qPochhammerInfinity ((-q) * (q ^ 2) ^ m) (q ^ 2) *
                qBinomialSeries (-q ^ 2) (q ^ 2)
                  ((-q) * (q ^ 2) ^ m)) by ring,
        hseries']

/-- Fubini's theorem identifies the endpoint series with the
odd-denominator series in the source proof. -/
theorem endpointSeries_eq_oddDenominatorSeries
    (q : ℂ) (hq : chapterDomain q) :
    endpointSeries q =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (-q ^ 2) q * (1 + q) *
          oddDenominatorSeries (-q) := by
  have hdouble := endpointDoubleTerm_summable q hq
  calc
    endpointSeries q =
        qPochhammerInfinity (-q) (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, endpointDoubleTerm q n m) := by
      rw [endpointSeries, ← tsum_mul_left]
      exact tsum_congr fun m => (endpointColumn_eq q m hq).symm
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          (∑' n : ℕ, ∑' m : ℕ, endpointDoubleTerm q n m) := by
      rw [hdouble.tsum_comm]
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          (qPochhammerInfinity (-q ^ 2) q * (1 + q) *
            oddDenominatorSeries (-q)) := by
      congr 1
      rw [oddDenominatorSeries, ← tsum_mul_left]
      exact tsum_congr fun n => endpointRow_eq_oddDenominatorTerm q n hq
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) q * (1 + q) *
            oddDenominatorSeries (-q) := by ring

/-! ## Equation (1.7.13) and the printed identity -/

/-- Multiplication by `(q;q^2)_infinity` changes a printed summand into
`q` times the endpoint product-tail summand. -/
theorem positiveOddProduct_mul_leftTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftTerm q n =
      q * endpointTerm q n := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 (n + 1)
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hOdd := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 (n + 1)
  have htail :
      q * (q ^ 2) ^ (n + 1) = q ^ 3 * (q ^ 2) ^ n := by
    rw [pow_succ]
    ring
  rw [hsplit]
  unfold leftTerm endpointTerm Entry_1_4_6.eulerParameterTerm
  rw [htail]
  field_simp [hEuler, hOdd]
  rw [RNotesQseries.triangular_succ, pow_add]
  simp only [Nat.succ_eq_add_one, pow_succ]
  ring

/-- The corresponding series-level product-tail cancellation. -/
theorem positiveOddProduct_mul_leftSeries
    (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftSeries q =
      q * endpointSeries q := by
  rw [leftSeries, endpointSeries, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n => positiveOddProduct_mul_leftTerm q n hq

/-- Euler's sign pairing shows that the product created by the endpoint row
evaluation is the reciprocal of `(q;q^2)_infinity`. -/
theorem endpoint_product_normalization (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) *
        (qPochhammerInfinity (-q ^ 2) q * (1 + q)) = 1 := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsign := qPochhammerInfinity_mul_neg q q hq
  have hsplit := qPochhammerInfinity_even_odd q q hq
  have hstep := qPochhammerInfinity_one_step (-q) q hq
  have hsplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplit
  have hsign' :
      qPochhammerInfinity q q * qPochhammerInfinity (-q) q =
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    convert hsign using 1 <;> (try rfl)
  have hstep' :
      qPochhammerInfinity (-q) q =
        (1 + q) * qPochhammerInfinity (-q ^ 2) q := by
    convert hstep using 1 <;> (try rfl)
    all_goals ring_nf
  have hEuler2 := eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  apply mul_right_cancel₀ hEuler2
  calc
    (qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (-q ^ 2) q * (1 + q))) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) =
        (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2)) *
            qPochhammerInfinity (-q) q := by rw [hstep']; ring
    _ = qPochhammerInfinity q q * qPochhammerInfinity (-q) q := by
      rw [← hsplit']
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) := hsign'
    _ = 1 * qPochhammerInfinity (q ^ 2) (q ^ 2) := by ring

/-- The product-normalized endpoint identity. -/
theorem positiveOddProduct_mul_endpointSeries
    (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * endpointSeries q =
      qPochhammerInfinity (-q) (q ^ 2) *
        oddDenominatorSeries (-q) := by
  rw [endpointSeries_eq_oddDenominatorSeries q hq]
  have hnorm := endpoint_product_normalization q hq
  calc
    qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) q * (1 + q) *
              oddDenominatorSeries (-q)) =
        qPochhammerInfinity (-q) (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) *
            (qPochhammerInfinity (-q ^ 2) q * (1 + q))) *
              oddDenominatorSeries (-q) := by ring
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          oddDenominatorSeries (-q) := by rw [hnorm]; ring

/-- Equation (1.7.13), kept in a denominator-free cross-multiplied form. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) ^ 2 * leftSeries q =
      q * qPochhammerInfinity (-q) (q ^ 2) *
        oddDenominatorSeries (-q) := by
  have hleft := positiveOddProduct_mul_leftSeries q hq
  have hendpoint := positiveOddProduct_mul_endpointSeries q hq
  calc
    qPochhammerInfinity q (q ^ 2) ^ 2 * leftSeries q =
        qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) * leftSeries q) := by ring
    _ = qPochhammerInfinity q (q ^ 2) *
          (q * endpointSeries q) := by rw [hleft]
    _ = q *
          (qPochhammerInfinity q (q ^ 2) * endpointSeries q) := by ring
    _ = q * qPochhammerInfinity (-q) (q ^ 2) *
          oddDenominatorSeries (-q) := by rw [hendpoint]; ring

/-- The alternating-base product splits into its odd and even factors. -/
theorem alternatingBaseProduct (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) (-q) =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have h := qPochhammerInfinity_even_odd (-q) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
  convert h using 1 <;> (try rfl)
  all_goals ring_nf

/-- Product algebra which converts the source's final denominator into
`phi(-q)`. -/
theorem final_product_bridge (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) ^ 2 *
        qPochhammerInfinity (-q) (-q) =
      qPochhammerInfinity (-q) (q ^ 2) * Entry_1_4_9.phiNeg q := by
  have hsplit := qPochhammerInfinity_even_odd q q hq
  have hsplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplit
  have hstep := qPochhammerInfinity_one_step (-q) q hq
  have hstep' :
      qPochhammerInfinity (-q) q =
        (1 + q) * qPochhammerInfinity (-q ^ 2) q := by
    convert hstep using 1 <;> (try rfl)
    all_goals ring_nf
  have hoddReciprocal :
      qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (-q) q = 1 := by
    rw [hstep']
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      endpoint_product_normalization q hq
  have hneg0 : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q
      (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
  have hphi := Entry_1_4_9.phiNeg_mul_neg_product q hq
  have hphi' :
      Entry_1_4_9.phiNeg q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity q q := by
    apply mul_right_cancel₀ hneg0
    calc
      Entry_1_4_9.phiNeg q * qPochhammerInfinity (-q) q =
          qPochhammerInfinity q q := hphi
      _ = (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity q q) *
              qPochhammerInfinity (-q) q := by
        rw [show (qPochhammerInfinity q (q ^ 2) *
              qPochhammerInfinity q q) *
              qPochhammerInfinity (-q) q =
            qPochhammerInfinity q q *
              (qPochhammerInfinity q (q ^ 2) *
                qPochhammerInfinity (-q) q) by ring,
          hoddReciprocal]
        ring
  rw [alternatingBaseProduct q hq, hphi', hsplit']
  ring

/-- Every denominator printed in Entry 1.7.6 is nonzero on the chapter
domain. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ, RNotes.Upstream.finiteQPoch q q n ≠ 0) ∧
      (∀ n : ℕ,
        RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) ≠ 0) ∧
      Entry_1_4_9.phiNeg q ≠ 0 :=
  Entry_1_7_5.sourceDenominators q hq

/-- The exact source architecture: the homogeneous Heine endpoint, the
auxiliary odd-denominator identity, and the final theta-product bridge. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) ^ 2 * leftSeries q =
        q * qPochhammerInfinity (-q) (q ^ 2) *
          oddDenominatorSeries (-q) ∧
      qPochhammerInfinity (-q) (-q) * oddDenominatorSeries (-q) =
        ramanujanTheta (-q) (-q ^ 7) := by
  constructor
  · exact sourceTransformation q hq
  · have haux := oddDenominatorIdentity (-q)
      (by simpa [chapterDomain] using hq)
    convert haux using 1 <;> (try rfl)
    all_goals ring_nf

/-- Entry 1.7.6 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have hsource := sourceTransformation q hq
  have haux := oddDenominatorIdentity (-q)
    (by simpa [chapterDomain] using hq)
  have haux' :
      qPochhammerInfinity (-q) (-q) * oddDenominatorSeries (-q) =
        ramanujanTheta (-q) (-q ^ 7) := by
    convert haux using 1 <;> (try rfl)
    all_goals ring_nf
  have hbridge := final_product_bridge q hq
  have hnegOdd0 : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2)
      (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) (Heine.norm_sq_lt_one q hq)
  have hcross :
      leftSeries q * Entry_1_4_9.phiNeg q =
        q * ramanujanTheta (-q) (-q ^ 7) := by
    apply mul_left_cancel₀ hnegOdd0
    calc
      qPochhammerInfinity (-q) (q ^ 2) *
            (leftSeries q * Entry_1_4_9.phiNeg q) =
          leftSeries q *
            (qPochhammerInfinity q (q ^ 2) ^ 2 *
              qPochhammerInfinity (-q) (-q)) := by
        rw [hbridge]
        ring
      _ = (qPochhammerInfinity q (q ^ 2) ^ 2 * leftSeries q) *
            qPochhammerInfinity (-q) (-q) := by ring
      _ = (q * qPochhammerInfinity (-q) (q ^ 2) *
            oddDenominatorSeries (-q)) *
              qPochhammerInfinity (-q) (-q) := by rw [hsource]
      _ = qPochhammerInfinity (-q) (q ^ 2) *
            (q * (qPochhammerInfinity (-q) (-q) *
              oddDenominatorSeries (-q))) := by ring
      _ = qPochhammerInfinity (-q) (q ^ 2) *
            (q * ramanujanTheta (-q) (-q ^ 7)) := by rw [haux']
  rw [statement]
  exact (eq_div_iff (sourceDenominators q hq).2.2).2 hcross

end RNotes.PartII.Chapter01.Entry_1_7_6


