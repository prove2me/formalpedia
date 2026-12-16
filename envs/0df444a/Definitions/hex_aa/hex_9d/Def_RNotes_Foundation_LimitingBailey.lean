-- Prove2me | Definitions.hex_aa.hex_9d.Def_RNotes_Foundation_LimitingBailey
-- name    : RNotes_Foundation_LimitingBailey
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:06.449068+00:00
-- url     : https://prove2.me/theorems/aa9d9322-3d72-5738-bac3-c881c7cb5a32
-- title:
--   Lost Notebook formalization support module Foundation.LimitingBailey
-- statement:
--   Support module `RNotes.Foundation.LimitingBailey` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.LimitingBailey of the rnote repository at ff7e780a.

import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# A reusable analytic limiting Bailey lemma

The finite Bailey relation is expanded as an absolutely summable double
series.  Antidiagonal summation recovers its beta side, while row summation
is evaluated by q-Gauss.  The theorem is specialized in the Slater identities
of Part II, Chapter 3.
-/

namespace RNotes.Foundation.LimitingBailey

open RNotes

/-- The disk on which all products and series in the limiting lemma converge. -/
def Disk (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The limiting-Bailey weight attached to the beta sequence. -/
noncomputable def betaTerm (q : ℂ) (beta : ℕ → ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n *
    q ^ RNotesQseries.triangular n * beta n

/-- The corresponding triangular weight on the alpha sequence. -/
noncomputable def weightedAlpha
    (q : ℂ) (alpha : ℕ → ℂ) (k : ℕ) : ℂ :=
  alpha k * q ^ RNotesQseries.triangular k

private theorem norm_q_pow_lt_one (q : ℂ) (hq : Disk q)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private theorem triangular_add_two (j k : ℕ) :
    RNotesQseries.triangular (j + k) =
      RNotesQseries.triangular j +
        RNotesQseries.triangular k + j * k := by
  have hj := RNotesQseries.two_mul_triangular j
  have hk := RNotesQseries.two_mul_triangular k
  have hjk := RNotesQseries.two_mul_triangular (j + k)
  nlinarith

private theorem summable_norm_pow_triangular (q : ℂ) (hq : Disk q) :
    Summable (fun n : ℕ => ‖q ^ RNotesQseries.triangular n‖) := by
  have htheta := (summable_thetaNatTerm q q hq).norm
  apply htheta.congr
  intro n
  rw [thetaNatTerm, ← pow_add]
  congr 2
  rw [RNotesQseries.triangular, forward_triangular_eq_choose_add]
  omega

/-- A uniformly bounded alpha sequence remains summable after multiplication
by the triangular limiting-Bailey weight. -/
theorem weightedAlpha_summable
    (q : ℂ) (hq : Disk q) (alpha : ℕ → ℂ)
    (halpha : ∀ k, ‖alpha k‖ ≤ 2) :
    Summable (weightedAlpha q alpha) := by
  have htri := summable_norm_pow_triangular q hq
  have hmajor : Summable (fun k : ℕ =>
      2 * ‖q ^ RNotesQseries.triangular k‖) := htri.mul_left 2
  apply hmajor.of_norm_bounded
  intro k
  rw [weightedAlpha, norm_mul]
  nlinarith [halpha k,
    norm_nonneg (q ^ RNotesQseries.triangular k)]

/-! ## Absolute double summability -/

/-- The limiting Bailey kernel after writing the outer index as `k+s`. -/
private noncomputable def doubleTerm
    (q : ℂ) (alpha : ℕ → ℂ) (k s : ℕ) : ℂ :=
  alpha k * Upstream.finiteQPoch (-q) q (k + s) *
      q ^ RNotesQseries.triangular (k + s) /
    (Upstream.finiteQPoch q q s *
      Upstream.finiteQPoch (q ^ 2) q (2 * k + s))

private theorem doubleTerm_summable
    (q : ℂ) (hq : Disk q) (alpha : ℕ → ℂ)
    (halpha : ∀ k, ‖alpha k‖ ≤ 2) :
    Summable (Function.uncurry (doubleTerm q alpha)) := by
  obtain ⟨Cneg, hCneg⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  have heulerInf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv1, hCinv1⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq heulerInf
  have hq2Inf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq
  obtain ⟨Cinv2, hCinv2⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) q hq hq2Inf
  have hCneg0 : 0 ≤ Cneg :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans (hCneg 0)
  have hCinv10 : 0 ≤ Cinv1 :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv1 0)
  have hCinv20 : 0 ≤ Cinv2 :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) q 0)⁻¹).trans (hCinv2 0)
  have htri := summable_norm_pow_triangular q hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (2 * Cneg * Cinv1 * Cinv2) *
        (‖q ^ RNotesQseries.triangular p.1‖ *
          ‖q ^ RNotesQseries.triangular p.2‖)) :=
    (htri.mul_of_nonneg htri (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).mul_left (2 * Cneg * Cinv1 * Cinv2)
  apply hmajor.of_norm_bounded
  rintro ⟨k, s⟩
  have hqpow :
      ‖q ^ RNotesQseries.triangular (k + s)‖ ≤
        ‖q ^ RNotesQseries.triangular k‖ *
          ‖q ^ RNotesQseries.triangular s‖ := by
    simp only [norm_pow, ← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    rw [triangular_add_two]
    omega
  rw [Function.uncurry_apply_pair, doubleTerm, div_eq_mul_inv, mul_inv]
  simp only [norm_mul]
  calc
    ‖alpha k‖ * ‖Upstream.finiteQPoch (-q) q (k + s)‖ *
          ‖q ^ RNotesQseries.triangular (k + s)‖ *
        (‖(Upstream.finiteQPoch q q s)⁻¹‖ *
          ‖(Upstream.finiteQPoch (q ^ 2) q (2 * k + s))⁻¹‖) ≤
        2 * Cneg *
          (‖q ^ RNotesQseries.triangular k‖ *
            ‖q ^ RNotesQseries.triangular s‖) *
          (Cinv1 * Cinv2) := by
      gcongr
      · exact halpha k
      · exact hCneg (k + s)
      · exact hCinv1 s
      · exact hCinv2 (2 * k + s)
    _ = (2 * Cneg * Cinv1 * Cinv2) *
          (‖q ^ RNotesQseries.triangular k‖ *
            ‖q ^ RNotesQseries.triangular s‖) := by ring

private theorem antidiagonal_eq_betaTerm
    (q : ℂ) (alpha beta : ℕ → ℂ)
    (hpair : ∀ n,
      (∑ k ∈ Finset.range (n + 1),
        alpha k /
          (Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch (q ^ 2) q (n + k))) = beta n)
    (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, doubleTerm q alpha p.1 p.2) =
      betaTerm q beta n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    (∑ k ∈ Finset.range n.succ,
        doubleTerm q alpha (k, n - k).1 (k, n - k).2) =
        Upstream.finiteQPoch (-q) q n *
          q ^ RNotesQseries.triangular n *
            (∑ k ∈ Finset.range (n + 1),
              alpha k /
                (Upstream.finiteQPoch q q (n - k) *
                  Upstream.finiteQPoch (q ^ 2) q (n + k))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using hk
      unfold doubleTerm
      rw [show k + (n - k) = n by omega,
        show 2 * k + (n - k) = n + k by omega]
      ring
    _ = betaTerm q beta n := by rw [hpair n, betaTerm]

/-! ## q-Gauss evaluation of each row -/

private noncomputable def gaussA (q : ℂ) (k : ℕ) : ℂ := q ^ k
private noncomputable def gaussB (q : ℂ) (k : ℕ) : ℂ := q ^ (2 * k + 1)

private theorem gaussA_ne_zero (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    gaussA q k ≠ 0 := pow_ne_zero k hq0

private theorem gauss_ratio (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    -(gaussB q k / gaussA q k) = -q ^ (k + 1) := by
  unfold gaussA gaussB
  field_simp [pow_ne_zero k hq0]
  rw [pow_add]
  ring

private theorem gauss_power (q : ℂ) (k s : ℕ) :
    gaussA q k ^ s * q ^ RNotesQseries.triangular s =
      q ^ (RNotesQseries.triangular s + k * s) := by
  unfold gaussA
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

private theorem gauss_denominatorAdmissible
    (q : ℂ) (hq : Disk q) (k : ℕ) :
    PartII.Chapter01.Entry_1_3_2.DenominatorAdmissible (gaussB q k) q := by
  intro s
  have hparameter : ‖gaussB q k * q‖ < 1 := by
    rw [show gaussB q k * q = q ^ (2 * k + 2) by
      unfold gaussB
      rw [← pow_succ]]
    exact norm_q_pow_lt_one q hq (2 * k + 2) (by omega)
  exact PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (gaussB q k * q) q hparameter hq s

private noncomputable def rowPrefactor
    (q : ℂ) (alpha : ℕ → ℂ) (k : ℕ) : ℂ :=
  alpha k * Upstream.finiteQPoch (-q) q k *
      q ^ RNotesQseries.triangular k /
    Upstream.finiteQPoch (q ^ 2) q (2 * k)

private theorem doubleTerm_eq_rowTerm
    (q : ℂ) (hq0 : q ≠ 0) (alpha : ℕ → ℂ) (k s : ℕ) :
    doubleTerm q alpha k s =
      rowPrefactor q alpha k *
        PartII.Chapter01.Entry_1_3_2.literalTerm
          (gaussA q k) (gaussB q k) q s := by
  have hnegSplit := finiteQPoch_add (-q) q k s
  have hposSplit := finiteQPoch_add (q ^ 2) q (2 * k) s
  have hpower := gauss_power q k s
  rw [doubleTerm, rowPrefactor, PartII.Chapter01.Entry_1_3_2.literalTerm]
  rw [show -gaussB q k / gaussA q k = -(gaussB q k / gaussA q k) by ring,
    gauss_ratio q hq0 k, triangular_add_two]
  rw [show Upstream.finiteQPoch (-q ^ (k + 1)) q s *
          gaussA q k ^ s * q ^ RNotesQseries.triangular s =
        Upstream.finiteQPoch (-q ^ (k + 1)) q s *
          (gaussA q k ^ s * q ^ RNotesQseries.triangular s) by ring,
    hpower, hnegSplit, hposSplit]
  simp only [show -q * q ^ k = -q ^ (k + 1) by rw [pow_succ']; ring,
    show q ^ 2 * q ^ (2 * k) = q * gaussB q k by
      unfold gaussB
      calc
        q ^ 2 * q ^ (2 * k) = q ^ (2 * k + 2) := by
          rw [← pow_add]
          congr 1
          omega
        _ = q * q ^ (2 * k + 1) := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
          ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem row_eq_qGaussSeries
    (q : ℂ) (hq0 : q ≠ 0) (alpha : ℕ → ℂ) (k : ℕ) :
    (∑' s : ℕ, doubleTerm q alpha k s) =
      rowPrefactor q alpha k *
        PartII.Chapter01.Entry_1_3_2.series (gaussA q k) (gaussB q k) q := by
  calc
    _ = ∑' s : ℕ, rowPrefactor q alpha k *
          PartII.Chapter01.Entry_1_3_2.literalTerm
            (gaussA q k) (gaussB q k) q s :=
      tsum_congr (doubleTerm_eq_rowTerm q hq0 alpha k)
    _ = rowPrefactor q alpha k *
        (∑' s : ℕ, PartII.Chapter01.Entry_1_3_2.literalTerm
          (gaussA q k) (gaussB q k) q s) := by rw [tsum_mul_left]
    _ = _ := by
      rw [PartII.Chapter01.Entry_1_3_2.tsum_literalTerm_eq_series
        (gaussA q k) (gaussB q k) q (gaussA_ne_zero q hq0 k)]

private theorem row_eq_closed
    (q : ℂ) (hq : Disk q) (hq0 : q ≠ 0)
    (alpha : ℕ → ℂ) (k : ℕ) :
    (∑' s : ℕ, doubleTerm q alpha k s) =
      qPochhammerInfinity (-q) q / qPochhammerInfinity (q ^ 2) q *
        weightedAlpha q alpha k := by
  have hcross := PartII.Chapter01.Entry_1_3_2.crossMultiplied
    (gaussA q k) (gaussB q k) q hq (gaussA_ne_zero q hq0 k)
    (gauss_denominatorAdmissible q hq k)
  rw [PartII.Chapter01.Entry_1_3_2.crossMultipliedStatement] at hcross
  have hnegA : -gaussA q k * q = -q ^ (k + 1) := by
    unfold gaussA
    rw [pow_succ]
    ring
  have hposB : gaussB q k * q = q ^ (2 * k + 2) := by
    unfold gaussB
    rw [← pow_succ]
  rw [hnegA, hposB] at hcross
  have hposSplit := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 2) q hq (2 * k)
  have hposSplit' :
      qPochhammerInfinity (q ^ 2) q =
        Upstream.finiteQPoch (q ^ 2) q (2 * k) *
          qPochhammerInfinity (q ^ (2 * k + 2)) q := by
    simpa only [show q ^ 2 * q ^ (2 * k) = q ^ (2 * k + 2) by
      rw [← pow_add]
      congr 1
      omega] using hposSplit
  have hnegSplit := qPochhammerInfinity_eq_finite_mul_shift (-q) q hq k
  have hnegSplit' :
      qPochhammerInfinity (-q) q =
        Upstream.finiteQPoch (-q) q k *
          qPochhammerInfinity (-q ^ (k + 1)) q := by
    simpa only [show -q * q ^ k = -q ^ (k + 1) by rw [pow_succ']; ring]
      using hnegSplit
  have hfinite :=
    PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq (2 * k)
  have hposInf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq
  have hratio :
      Upstream.finiteQPoch (-q) q k /
          Upstream.finiteQPoch (q ^ 2) q (2 * k) *
            PartII.Chapter01.Entry_1_3_2.series (gaussA q k) (gaussB q k) q =
        qPochhammerInfinity (-q) q / qPochhammerInfinity (q ^ 2) q := by
    apply (eq_div_iff hposInf).2
    rw [hposSplit']
    field_simp [hfinite]
    calc
      Upstream.finiteQPoch (-q) q k *
            PartII.Chapter01.Entry_1_3_2.series (gaussA q k) (gaussB q k) q *
            qPochhammerInfinity (q ^ (2 * k + 2)) q =
          Upstream.finiteQPoch (-q) q k *
            (qPochhammerInfinity (q ^ (2 * k + 2)) q *
              PartII.Chapter01.Entry_1_3_2.series (gaussA q k) (gaussB q k) q) := by ring
      _ = Upstream.finiteQPoch (-q) q k *
            qPochhammerInfinity (-q ^ (k + 1)) q := by rw [hcross]
      _ = qPochhammerInfinity (-q) q := hnegSplit'.symm
  rw [row_eq_qGaussSeries q hq0 alpha k, rowPrefactor]
  simp only [weightedAlpha, div_eq_mul_inv]
  rw [show alpha k * Upstream.finiteQPoch (-q) q k *
          q ^ RNotesQseries.triangular k *
          (Upstream.finiteQPoch (q ^ 2) q (2 * k))⁻¹ *
          PartII.Chapter01.Entry_1_3_2.series (gaussA q k) (gaussB q k) q =
        (alpha k * q ^ RNotesQseries.triangular k) *
          (Upstream.finiteQPoch (-q) q k /
            Upstream.finiteQPoch (q ^ 2) q (2 * k) *
              PartII.Chapter01.Entry_1_3_2.series
                (gaussA q k) (gaussB q k) q) by
      simp only [div_eq_mul_inv]
      ring,
    hratio]
  ring

/-! ## Limiting Bailey theorem -/

/-- A uniformly bounded finite Bailey pair may be passed to the limit.  The
proof records both summation orders of the absolutely summable double kernel;
the row order is the q-Gauss evaluation. -/
theorem limiting_identity
    (q : ℂ) (hq : Disk q) (hq0 : q ≠ 0)
    (alpha beta : ℕ → ℂ)
    (halpha : ∀ k, ‖alpha k‖ ≤ 2)
    (hpair : ∀ n,
      (∑ k ∈ Finset.range (n + 1),
        alpha k /
          (Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch (q ^ 2) q (n + k))) = beta n) :
    (∑' n : ℕ, betaTerm q beta n) =
      qPochhammerInfinity (-q) q / qPochhammerInfinity (q ^ 2) q *
        (∑' k : ℕ, weightedAlpha q alpha k) := by
  have hdouble : Summable (fun p : ℕ × ℕ =>
      doubleTerm q alpha p.1 p.2) := by
    first | exact doubleTerm_summable q hq alpha halpha
          | (have hsimpa_aux := doubleTerm_summable q hq alpha halpha; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := doubleTerm_summable q hq alpha halpha; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using doubleTerm_summable q hq alpha halpha)
          | simpa [Function.uncurry_apply_pair] using doubleTerm_summable q hq alpha halpha
  calc
    (∑' n : ℕ, betaTerm q beta n) =
        ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          doubleTerm q alpha p.1 p.2 := by
      apply tsum_congr
      intro n
      exact (antidiagonal_eq_betaTerm q alpha beta hpair n).symm
    _ = ∑' p : ℕ × ℕ, doubleTerm q alpha p.1 p.2 :=
      (PartII.Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hdouble).symm
    _ = ∑' k : ℕ, ∑' s : ℕ, doubleTerm q alpha k s :=
      hdouble.tsum_prod
    _ = ∑' k : ℕ,
        (qPochhammerInfinity (-q) q / qPochhammerInfinity (q ^ 2) q) *
          weightedAlpha q alpha k := by
      apply tsum_congr
      exact row_eq_closed q hq hq0 alpha
    _ = _ := by rw [tsum_mul_left]

end RNotes.Foundation.LimitingBailey


