-- Prove2me | Definitions.hex_de.hex_44.Def_RNotes_PartII_Chapter01_Entry_1_7_8
-- name    : RNotes_PartII_Chapter01_Entry_1_7_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:31.714332+00:00
-- url     : https://prove2.me/theorems/de44fb2d-853a-5a7b-948b-db8a3cdf520e
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_8
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 33 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_8 of the rnote repository at 10f18208.

import Definitions.hex_75.hex_b3.Def_RNotes_PartII_Chapter01_Entry_1_7_7

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.8

Entry 1.7.8, notebook page 35 and printed pages 34--35, states

    sum n>=0 (-q;q^2)_n q^(n(n+1)/2) /
        ((q;q)_n (q;q^2)_(n+1)) = f(-q^3,-q^5) / phi(-q).

The source first takes the homogeneous endpoint `b = 0` in the `h = 2`
Heine transformation.  We realize that endpoint directly as an absolutely
summable double series, so the intermediate quotient `(c/b;q)_n` is never
formed at zero.

For the auxiliary identity

    (q;q)_infinity * sum n>=0 q^n/(q;q)_(2n) = f(q^3,q^5),

the printed proof introduces a square root and applies the q-binomial and
Jacobi product identities.  Here we retain the square root only as a device
for projecting the q-binomial series onto its even coefficients.  A direct
reindexing of the even theta terms then gives `f(q^3,q^5)`.  Thus the key
step is an elementary parity argument rather than a comparison of product
expansions.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_8

open RNotes
open scoped Topology

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left of Entry 1.7.8. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
      q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))

/-- The series printed on the left of Entry 1.7.8. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.8 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    ramanujanTheta (-q ^ 3) (-q ^ 5) / Entry_1_4_9.phiNeg q

/-! ## The auxiliary even-denominator series -/

/-- The summand on the left of equation (1.7.17). -/
noncomputable def evenDenominatorTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / RNotes.Upstream.finiteQPoch q q (2 * n)

/-- The series on the left of equation (1.7.17). -/
noncomputable def evenDenominatorSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, evenDenominatorTerm q n

/-! ## An elementary even-index theta projection -/

/-- Exponent identity for a positive even theta index. -/
theorem positive_even_exponent (n : ℕ) :
    n + 2 * Nat.choose (2 * n) 2 =
      3 * n + 8 * Nat.choose n 2 := by
  have hbig := Entry_1_7_6.two_choose_add_eq_sq (2 * n)
  have hsmall := Entry_1_7_6.two_choose_add_eq_sq n
  nlinarith

/-- Exponent identity for a negative even theta index. -/
theorem negative_even_exponent (n : ℕ) :
    3 * n + 2 * Nat.choose (2 * n) 2 =
      5 * n + 8 * Nat.choose n 2 := by
  have hbig := Entry_1_7_6.two_choose_add_eq_sq (2 * n)
  have hsmall := Entry_1_7_6.two_choose_add_eq_sq n
  nlinarith

/-- Integers parametrize the even integers by `n -> 2n`. -/
noncomputable def evenIntEquiv : ℤ ≃ {k : ℤ // Even k} :=
  Equiv.ofBijective
    (fun n : ℤ => (⟨2 * n, ⟨n, by ring⟩⟩ : {k : ℤ // Even k}))
    ⟨by
      intro m n h
      have hval := congrArg Subtype.val h
      dsimp at hval
      omega,
    by
      rintro ⟨k, ⟨n, hn⟩⟩
      refine ⟨n, ?_⟩
      apply Subtype.ext
      dsimp
      omega⟩

/-- At the even index `2n`, the square-root theta term is the term of
`f(q^3,q^5)` at the reindexed integer `n`. -/
theorem thetaTerm_even (q z : ℂ) (hz : z ^ 2 = q) (n : ℤ) :
    ramanujanThetaTerm z (z * q) (2 * n) =
      ramanujanThetaTerm (q ^ 3) (q ^ 5) n := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm z (z * q) ((2 * n : ℕ) : ℤ) =
        ramanujanThetaTerm (q ^ 3) (q ^ 5) (n : ℤ)
      rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_natCast]
      unfold thetaNatTerm
      rw [show z * (z * q) = q ^ 2 by
            calc
              z * (z * q) = z ^ 2 * q := by ring
              _ = q ^ 2 := by rw [hz]; ring,
        show q ^ 3 * q ^ 5 = q ^ 8 by ring,
        pow_mul z 2 n, hz,
        ← pow_mul q 2 (Nat.choose (2 * n) 2),
        ← pow_mul q 3 n, ← pow_mul q 8 (Nat.choose n 2)]
      calc
        q ^ n * q ^ (2 * Nat.choose (2 * n) 2) =
            q ^ (n + 2 * Nat.choose (2 * n) 2) := by rw [pow_add]
        _ = q ^ (3 * n + 8 * Nat.choose n 2) := by
          rw [positive_even_exponent]
        _ = q ^ (3 * n) * q ^ (8 * Nat.choose n 2) := by
          rw [pow_add]
  | negSucc n =>
      change ramanujanThetaTerm z (z * q)
          (-((2 * (n + 1) : ℕ) : ℤ)) =
        ramanujanThetaTerm (q ^ 3) (q ^ 5) (-((n + 1 : ℕ) : ℤ))
      rw [ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm
      rw [show z * (z * q) = q ^ 2 by
            calc
              z * (z * q) = z ^ 2 * q := by ring
              _ = q ^ 2 := by rw [hz]; ring,
        show q ^ 3 * q ^ 5 = q ^ 8 by ring,
        pow_mul (z * q) 2 (n + 1),
        show (z * q) ^ 2 = q ^ 3 by rw [mul_pow, hz]; ring,
        ← pow_mul q 3 (n + 1),
        ← pow_mul q 2 (Nat.choose (2 * (n + 1)) 2),
        ← pow_mul q 5 (n + 1),
        ← pow_mul q 8 (Nat.choose (n + 1) 2)]
      calc
        q ^ (3 * (n + 1)) *
              q ^ (2 * Nat.choose (2 * (n + 1)) 2) =
            q ^ (3 * (n + 1) +
              2 * Nat.choose (2 * (n + 1)) 2) := by rw [pow_add]
        _ = q ^ (5 * (n + 1) +
              8 * Nat.choose (n + 1) 2) := by
          rw [negative_even_exponent]
        _ = q ^ (5 * (n + 1)) *
              q ^ (8 * Nat.choose (n + 1) 2) := by rw [pow_add]

/-- Direct parity projection of the two square-root theta series. -/
theorem theta_even_projection (q z : ℂ) (hq : chapterDomain q)
    (hz : z ^ 2 = q) :
    ramanujanTheta z (z * q) + ramanujanTheta (-z) (-z * q) =
      2 * ramanujanTheta (q ^ 3) (q ^ 5) := by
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
  have htarget : ThetaSummable (q ^ 3) (q ^ 5) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show q ^ 3 * q ^ 5 = q ^ 8 by ring] using hq8
  let f : ℤ → ℂ := fun k =>
    ramanujanThetaTerm z (z * q) k +
      ramanujanThetaTerm (-z) (-z * q) k
  have hf : Summable f := hfirst.add hsecond
  let evenSet : Set ℤ := {k | Even k}
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl evenSet
  have heven :
      (∑' k : evenSet, f k) =
        2 * ramanujanTheta (q ^ 3) (q ^ 5) := by
    calc
      (∑' k : evenSet, f k) = ∑' n : ℤ, f (2 * n) := by
        first | exact (evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm
              | (have hsimpa_aux := (evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm; simp [evenSet, evenIntEquiv, two_mul] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm; simp [evenSet, evenIntEquiv, two_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta evenSet; simpa [evenSet, evenIntEquiv, two_mul] using (evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | (delta evenIntEquiv; simpa [evenSet, evenIntEquiv, two_mul] using (evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | (delta two_mul; simpa [evenSet, evenIntEquiv, two_mul] using (evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | simpa [evenSet, evenIntEquiv, two_mul] using (evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm
      _ = ∑' n : ℤ,
          2 * ramanujanThetaTerm (q ^ 3) (q ^ 5) n := by
        apply tsum_congr
        intro n
        dsimp [f]
        rw [Entry_1_7_6.thetaTerm_neg_even q z n,
          thetaTerm_even q z hz n]
        ring
      _ = 2 * ∑' n : ℤ,
          ramanujanThetaTerm (q ^ 3) (q ^ 5) n := by
        rw [tsum_mul_left]
      _ = 2 * ramanujanTheta (q ^ 3) (q ^ 5) := by
        rw [ramanujanTheta]
  have hodd :
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, f k) = 0 := by
    have hterm : ∀ k : {k : ℤ // k ∈ evenSetᶜ}, f k = 0 := by
      rintro ⟨k, hk⟩
      have hnotEven : ¬Even k := by
        simpa [evenSet] using hk
      rcases Int.even_or_odd k with heven' | ⟨n, hn⟩
      · exact (hnotEven heven').elim
      · have hkform : k = 2 * n + 1 := by omega
        dsimp [f]
        rw [hkform, Entry_1_7_6.thetaTerm_neg_odd]
        ring
    calc
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, f k) =
          ∑' _k : {k : ℤ // k ∈ evenSetᶜ}, (0 : ℂ) :=
        tsum_congr hterm
      _ = 0 := tsum_zero
  rw [heven, hodd, add_zero] at hsplit
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm z (z * q) n) +
          ∑' n : ℤ, ramanujanThetaTerm (-z) (-z * q) n =
        ∑' n : ℤ, f n := (hfirst.tsum_add hsecond).symm
    _ = 2 * ramanujanTheta (q ^ 3) (q ^ 5) := hsplit.symm

/-! ## Equation (1.7.17) from q-binomial parity -/

/-- The even q-binomial coefficient becomes the summand in (1.7.17). -/
theorem qBinomialTerm_zero_even (q z : ℂ) (hz : z ^ 2 = q) (n : ℕ) :
    qBinomialTerm 0 q z (2 * n) = evenDenominatorTerm q n := by
  rw [Entry_1_7_6.qBinomialTerm_zero]
  unfold evenDenominatorTerm
  rw [pow_mul z 2 n, hz]

/-- Even-coefficient projection of the q-binomial series. -/
theorem qBinomial_even_projection (q z : ℂ) (hq : chapterDomain q)
    (hz : z ^ 2 = q) :
    qBinomialSeries 0 q z + qBinomialSeries 0 q (-z) =
      2 * evenDenominatorSeries q := by
  have hzlt := Entry_1_7_6.sqrt_norm_lt_one q z hq hz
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
        ∑' n : ℕ, qBinomialTerm 0 q z (2 * n) :=
    tsum_congr (Entry_1_7_6.qBinomialTerm_zero_neg_even q z)
  have heqOdd :
      (∑' n : ℕ, qBinomialTerm 0 q (-z) (2 * n + 1)) =
        -(∑' n : ℕ, qBinomialTerm 0 q z (2 * n + 1)) := by
    calc
      (∑' n : ℕ, qBinomialTerm 0 q (-z) (2 * n + 1)) =
          ∑' n : ℕ, -qBinomialTerm 0 q z (2 * n + 1) :=
        tsum_congr (Entry_1_7_6.qBinomialTerm_zero_neg_odd q z)
      _ = -(∑' n : ℕ, qBinomialTerm 0 q z (2 * n + 1)) := by
        rw [tsum_neg]
  have hevenSeries :
      (∑' n : ℕ, qBinomialTerm 0 q z (2 * n)) =
        evenDenominatorSeries q := by
    rw [evenDenominatorSeries]
    exact tsum_congr (qBinomialTerm_zero_even q z hz)
  rw [heqEven, heqOdd, hevenSeries]
  ring

/-- Equation (1.7.17), proved by q-binomial even projection and direct theta
reindexing. -/
theorem evenDenominatorIdentity (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q q * evenDenominatorSeries q =
      ramanujanTheta (q ^ 3) (q ^ 5) := by
  by_cases hq0 : q = 0
  · subst q
    have hseries : evenDenominatorSeries 0 = 1 := by
      rw [evenDenominatorSeries, tsum_eq_single 0]
      · simp [evenDenominatorTerm]
      · intro n hn
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [evenDenominatorTerm, Nat.ne_of_gt hnpos]
    rw [hseries]
    rw [show (0 : ℂ) ^ 3 = 0 by norm_num,
      show (0 : ℂ) ^ 5 = 0 by norm_num]
    rw [ramanujanTheta_right_zero]
    simp [qPochhammerInfinity, qPochhammerFactor]
  · rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨z, hz⟩
    have hz' : z ^ 2 = q := by simpa using hz
    have hbin := qBinomial_even_projection q z hq hz'
    have htheta := theta_even_projection q z hq hz'
    have hplus := Entry_1_7_6.euler_mul_qBinomial_eq_theta q z hq hq0 hz'
    have hminus := Entry_1_7_6.euler_mul_qBinomial_eq_theta q (-z) hq hq0 (by
      simpa using hz')
    have hscaled :
        qPochhammerInfinity q q *
            (qBinomialSeries 0 q z + qBinomialSeries 0 q (-z)) =
          ramanujanTheta z (z * q) +
            ramanujanTheta (-z) (-z * q) := by
      calc
        qPochhammerInfinity q q *
              (qBinomialSeries 0 q z + qBinomialSeries 0 q (-z)) =
            qPochhammerInfinity q q * qBinomialSeries 0 q z +
              qPochhammerInfinity q q * qBinomialSeries 0 q (-z) := by ring
        _ = ramanujanTheta z (z * q) +
              ramanujanTheta (-z) (-z * q) := by rw [hplus, hminus]
    rw [hbin, htheta] at hscaled
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    calc
      2 * (qPochhammerInfinity q q * evenDenominatorSeries q) =
          qPochhammerInfinity q q * (2 * evenDenominatorSeries q) := by ring
      _ = 2 * ramanujanTheta (q ^ 3) (q ^ 5) := hscaled

/-! ## The homogeneous `b = 0` endpoint of Heine's transformation -/

/-- The endpoint kernel for `a=-q^2` and `c=t=-q`. -/
noncomputable def endpointDoubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
    Entry_1_4_6.eulerParameterTerm q 1 m * (q ^ 2) ^ (n * m)

/-- The transformed product-tail summand at the homogeneous endpoint. -/
noncomputable def endpointTerm (q : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m *
      Entry_1_4_6.eulerParameterTerm q 1 m *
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
  have hsecond := Entry_1_4_8.eulerParameterSeries_summable q 1 hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm (-q ^ 2) (q ^ 2) (-q) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q 1 p.2‖) :=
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
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q 1 m))))

/-- The mixed factor can be absorbed into the Euler parameter along rows. -/
theorem endpointDoubleTerm_eq_row (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
        Entry_1_4_6.eulerParameterTerm q ((q ^ 2) ^ n) m := by
  unfold endpointDoubleTerm Entry_1_4_6.eulerParameterTerm
  rw [one_pow, ← pow_mul]
  ring

/-- Euler's product evaluates one row. -/
theorem endpointRow_eq (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, endpointDoubleTerm q n m) =
      qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
        qPochhammerInfinity (-q * (q ^ 2) ^ n) q := by
  calc
    (∑' m : ℕ, endpointDoubleTerm q n m) =
        ∑' m : ℕ,
          qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
            Entry_1_4_6.eulerParameterTerm q ((q ^ 2) ^ n) m :=
      tsum_congr (endpointDoubleTerm_eq_row q n)
    _ = qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
          Entry_1_4_6.eulerParameterSeries q ((q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm (-q ^ 2) (q ^ 2) (-q) n *
          qPochhammerInfinity (-q * (q ^ 2) ^ n) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q ((q ^ 2) ^ n) hq]
      congr 2
      ring

/-- The two parity splittings needed to normalize an endpoint row. -/
theorem finiteEndpointProducts (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-q) q (2 * n) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n ∧
      RNotes.Upstream.finiteQPoch (-q) (-q) (2 * n) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  constructor
  · have h := Entry_1_4_6.finitePoch_even_odd (-q) q n
    convert h using 1 ; ring_nf
  · have h := Entry_1_4_6.finitePoch_even_odd (-q) (-q) n
    convert h using 1 ; ring_nf

/-- Each row is the global `(-q;q)_infinity` product times the
even-denominator summand in (1.7.16). -/
theorem endpointRow_eq_evenDenominatorTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, endpointDoubleTerm q n m) =
      qPochhammerInfinity (-q) q * evenDenominatorTerm (-q) n := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-q) q hq (2 * n)
  have hproducts := finiteEndpointProducts q n
  have htail : -q * (q ^ 2) ^ n = -q * q ^ (2 * n) := by
    rw [pow_mul]
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hnegOdd :
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n ≠ 0 :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2 n
  have hnegEven :
      RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n ≠ 0 :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2 n
  rw [endpointRow_eq q n hq, hsplit]
  unfold qBinomialTerm qBinomialCoefficient evenDenominatorTerm
  rw [hproducts.1, htail, hproducts.2]
  field_simp [hEuler, hnegOdd, hnegEven]

/-- The mixed factor can instead be absorbed into the q-binomial argument
along columns. -/
theorem endpointDoubleTerm_eq_column (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q 1 m *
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
          (Entry_1_4_6.eulerParameterTerm q 1 m *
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
              (Entry_1_4_6.eulerParameterTerm q 1 m *
                qBinomialSeries (-q ^ 2) (q ^ 2)
                  ((-q) * (q ^ 2) ^ m)) =
            RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m *
              Entry_1_4_6.eulerParameterTerm q 1 m *
              (qPochhammerInfinity ((-q) * (q ^ 2) ^ m) (q ^ 2) *
                qBinomialSeries (-q ^ 2) (q ^ 2)
                  ((-q) * (q ^ 2) ^ m)) by ring,
        hseries']

/-- Fubini's theorem identifies the endpoint series with the
even-denominator series in the source proof. -/
theorem endpointSeries_eq_evenDenominatorSeries
    (q : ℂ) (hq : chapterDomain q) :
    endpointSeries q =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (-q) q * evenDenominatorSeries (-q) := by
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
          (qPochhammerInfinity (-q) q *
            evenDenominatorSeries (-q)) := by
      congr 1
      rw [evenDenominatorSeries, ← tsum_mul_left]
      exact tsum_congr fun n => endpointRow_eq_evenDenominatorTerm q n hq
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q) q * evenDenominatorSeries (-q) := by ring

/-! ## Equation (1.7.16) and the printed identity -/

/-- Multiplication by `(q;q^2)_infinity` changes a printed summand into the
endpoint product-tail summand. -/
theorem positiveOddProduct_mul_leftTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftTerm q n = endpointTerm q n := by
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
  simp

/-- The corresponding series-level product-tail cancellation. -/
theorem positiveOddProduct_mul_leftSeries
    (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftSeries q = endpointSeries q := by
  rw [leftSeries, endpointSeries, ← tsum_mul_left]
  exact tsum_congr fun n => positiveOddProduct_mul_leftTerm q n hq

/-- Euler's sign pairing makes the positive odd product reciprocal to
`(-q;q)_infinity`. -/
theorem positiveOdd_mul_negativeProduct (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (-q) q = 1 := by
  have hstep := qPochhammerInfinity_one_step (-q) q hq
  have hstep' :
      qPochhammerInfinity (-q) q =
        (1 + q) * qPochhammerInfinity (-q ^ 2) q := by
    convert hstep using 1 <;> (try rfl)
    all_goals ring_nf
  rw [hstep']
  calc
    qPochhammerInfinity q (q ^ 2) *
          ((1 + q) * qPochhammerInfinity (-q ^ 2) q) =
        qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (-q ^ 2) q * (1 + q)) := by ring
    _ = 1 := Entry_1_7_6.endpoint_product_normalization q hq

/-- Equation (1.7.16), including the square on `(-q;q)_infinity`. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
      qPochhammerInfinity (-q) q ^ 2 *
        qPochhammerInfinity (-q) (q ^ 2) *
          evenDenominatorSeries (-q) := by
  have hleft := positiveOddProduct_mul_leftSeries q hq
  have hendpoint := endpointSeries_eq_evenDenominatorSeries q hq
  have hreciprocal := positiveOdd_mul_negativeProduct q hq
  have hpositive0 : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2)
      hq (Heine.norm_sq_lt_one q hq)
  apply mul_left_cancel₀ hpositive0
  calc
    qPochhammerInfinity q (q ^ 2) * leftSeries q =
        endpointSeries q := hleft
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q) q * evenDenominatorSeries (-q) :=
      hendpoint
    _ = qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (-q) q ^ 2 *
            qPochhammerInfinity (-q) (q ^ 2) *
              evenDenominatorSeries (-q)) := by
      rw [show qPochhammerInfinity q (q ^ 2) *
              (qPochhammerInfinity (-q) q ^ 2 *
                qPochhammerInfinity (-q) (q ^ 2) *
                  evenDenominatorSeries (-q)) =
            (qPochhammerInfinity q (q ^ 2) *
              qPochhammerInfinity (-q) q) *
                qPochhammerInfinity (-q) q *
                  qPochhammerInfinity (-q) (q ^ 2) *
                    evenDenominatorSeries (-q) by ring,
        hreciprocal]
      ring

/-- Product algebra converting equation (1.7.16) and (1.7.17) to the
denominator `phi(-q)`. -/
theorem final_product_bridge (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) q ^ 2 *
        qPochhammerInfinity (-q) (q ^ 2) * Entry_1_4_9.phiNeg q =
      qPochhammerInfinity (-q) (-q) := by
  have hphi := Entry_1_4_9.phiNeg_mul_neg_product q hq
  have hsplit := qPochhammerInfinity_even_odd q q hq
  have hsplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplit
  have hreciprocal := positiveOdd_mul_negativeProduct q hq
  rw [Entry_1_7_6.alternatingBaseProduct q hq]
  apply mul_right_cancel₀
    (qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q
      (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq)
  calc
    (qPochhammerInfinity (-q) q ^ 2 *
          qPochhammerInfinity (-q) (q ^ 2) * Entry_1_4_9.phiNeg q) *
          qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) q ^ 2 *
          qPochhammerInfinity (-q) (q ^ 2) *
            (Entry_1_4_9.phiNeg q * qPochhammerInfinity (-q) q) := by ring
    _ = qPochhammerInfinity (-q) q ^ 2 *
          qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity q q := by rw [hphi]
    _ = qPochhammerInfinity (-q) q ^ 2 *
          qPochhammerInfinity (-q) (q ^ 2) *
            (qPochhammerInfinity q (q ^ 2) *
              qPochhammerInfinity (q ^ 2) (q ^ 2)) := by rw [hsplit']
    _ = (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q) *
            qPochhammerInfinity (-q) q *
              qPochhammerInfinity (-q) (q ^ 2) *
                qPochhammerInfinity (q ^ 2) (q ^ 2) := by ring
    _ = qPochhammerInfinity (-q) q *
          qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      rw [hreciprocal]
      ring
    _ = (qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2)) *
            qPochhammerInfinity (-q) q := by ring

/-- Every denominator printed in Entry 1.7.8 is nonzero on the chapter
domain. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ, RNotes.Upstream.finiteQPoch q q n ≠ 0) ∧
      (∀ n : ℕ,
        RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) ≠ 0) ∧
      Entry_1_4_9.phiNeg q ≠ 0 :=
  Entry_1_7_6.sourceDenominators q hq

/-- The exact source architecture: the homogeneous Heine endpoint, the
auxiliary even-denominator identity, and the final theta-product bridge. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
        qPochhammerInfinity (-q) q ^ 2 *
          qPochhammerInfinity (-q) (q ^ 2) *
            evenDenominatorSeries (-q) ∧
      qPochhammerInfinity (-q) (-q) * evenDenominatorSeries (-q) =
        ramanujanTheta (-q ^ 3) (-q ^ 5) := by
  constructor
  · exact sourceTransformation q hq
  · have haux := evenDenominatorIdentity (-q)
      (by simpa [chapterDomain] using hq)
    convert haux using 1 <;> (try rfl)
    all_goals ring_nf

/-- Entry 1.7.8 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have hsource := sourceTransformation q hq
  have haux := evenDenominatorIdentity (-q)
    (by simpa [chapterDomain] using hq)
  have haux' :
      qPochhammerInfinity (-q) (-q) * evenDenominatorSeries (-q) =
        ramanujanTheta (-q ^ 3) (-q ^ 5) := by
    convert haux using 1 <;> (try rfl)
    all_goals ring_nf
  have hbridge := final_product_bridge q hq
  have hcross :
      leftSeries q * Entry_1_4_9.phiNeg q =
        ramanujanTheta (-q ^ 3) (-q ^ 5) := by
    calc
      leftSeries q * Entry_1_4_9.phiNeg q =
          (qPochhammerInfinity (-q) q ^ 2 *
            qPochhammerInfinity (-q) (q ^ 2) *
              evenDenominatorSeries (-q)) * Entry_1_4_9.phiNeg q := by
        rw [hsource]
      _ = (qPochhammerInfinity (-q) q ^ 2 *
            qPochhammerInfinity (-q) (q ^ 2) * Entry_1_4_9.phiNeg q) *
              evenDenominatorSeries (-q) := by ring
      _ = qPochhammerInfinity (-q) (-q) *
            evenDenominatorSeries (-q) := by rw [hbridge]
      _ = ramanujanTheta (-q ^ 3) (-q ^ 5) := haux'
  rw [statement]
  exact (eq_div_iff (sourceDenominators q hq).2.2).2 hcross

end RNotes.PartII.Chapter01.Entry_1_7_8


