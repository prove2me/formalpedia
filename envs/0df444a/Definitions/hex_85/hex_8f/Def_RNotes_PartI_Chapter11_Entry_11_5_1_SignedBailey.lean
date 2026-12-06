-- Prove2me | Definitions.hex_85.hex_8f.Def_RNotes_PartI_Chapter11_Entry_11_5_1_SignedBailey
-- name    : RNotes_PartI_Chapter11_Entry_11_5_1_SignedBailey
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:12:43.593913+00:00
-- url     : https://prove2.me/theorems/858f616f-5cfc-5526-a1ad-1a9bf84878d4
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_5_1_SignedBailey
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey of the rnote repository at 10f18208.

import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Signed one-parameter limiting Bailey lemma, adapted from the positive-weight proof. -/
namespace RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey
open RNotes

def Disk (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The limiting-Bailey weight attached to the beta sequence. -/
noncomputable def betaTerm (q : ℂ) (beta : ℕ → ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q q n *
    (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n * beta n

/-- The corresponding triangular weight on the alpha sequence. -/
noncomputable def weightedAlpha
    (q : ℂ) (alpha : ℕ → ℂ) (k : ℕ) : ℂ :=
  alpha k * (-1 : ℂ) ^ k * q ^ RNotesQseries.triangular k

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

private noncomputable def doubleTerm
    (q : ℂ) (alpha : ℕ → ℂ) (k s : ℕ) : ℂ :=
  alpha k * Upstream.finiteQPoch q q (k + s) *
      (-1 : ℂ) ^ (k+s) * q ^ RNotesQseries.triangular (k + s) /
    (Upstream.finiteQPoch q q s *
      Upstream.finiteQPoch (q ^ 2) q (2 * k + s))

private theorem doubleTerm_summable
    (q : ℂ) (hq : Disk q) (alpha : ℕ → ℂ)
    (halpha : ∀ k, ‖alpha k‖ ≤ 2) :
    Summable (Function.uncurry (doubleTerm q alpha)) := by
  obtain ⟨Cneg, hCneg⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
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
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans (hCneg 0)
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
  have hsign : ‖(-1 : ℂ) ^ (k+s)‖ = 1 := by simp
  simp only [norm_mul, hsign, mul_one]
  calc
    ‖alpha k‖ * ‖Upstream.finiteQPoch q q (k + s)‖ *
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
        Upstream.finiteQPoch q q n *
          (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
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


open RNotes.PartII.Chapter01

private theorem row_eq_closed
    (q : ℂ) (hq : Disk q) (hq0 : q ≠ 0)
    (alpha : ℕ → ℂ) (k : ℕ) :
    (∑' s : ℕ, doubleTerm q alpha k s) =
      (1-q) * weightedAlpha q alpha k := by
  let a : ℂ := -(q^k)
  let b : ℂ := q^(2*k+1)
  let F := Upstream.finiteQPoch (R := ℂ)
  let I := qPochhammerInfinity
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hq0)
  have hA : -b/a = q^(k+1) := by
    dsimp [a,b]
    apply (div_eq_iff (neg_ne_zero.mpr (pow_ne_zero k hq0))).2
    rw [show 2*k+1=(k+1)+k by omega,pow_add]
    ring
  have hbq : b*q = q^(2*k+2) := by
    dsimp [b]
    rw [← pow_succ]
  have hqa : -a*q = q^(k+1) := by
    dsimp [a]
    rw [neg_neg,pow_succ]
  have htail : q^2*q^(2*k) = q^(2*k+2) := by
    rw [← pow_add]
    congr 1
    omega
  have hadm : Entry_1_3_2.DenominatorAdmissible b q := by
    intro s
    rw [hbq]
    exact finiteQPoch_ne_zero_of_norm_lt_one _ _ (norm_q_pow_lt_one q hq _ (by omega)) hq s
  have hcross := Entry_1_3_2.crossMultiplied a b q hq ha hadm
  rw [Entry_1_3_2.crossMultipliedStatement,hqa,hbq] at hcross
  have hsplit1 : I q q = F q q k * I (q^(k+1)) q := by
    simpa only [I,F,show q*q^k=q^(k+1) by rw [pow_succ']] using
      qPochhammerInfinity_eq_finite_mul_shift q q hq k
  have hsplit2 : I (q^2) q = F (q^2) q (2*k) * I (q^(2*k+2)) q := by
    calc
      I (q^2) q =
          F (q^2) q (2*k) * I ((q^2) * q^(2*k)) q :=
        qPochhammerInfinity_eq_finite_mul_shift (q^2) q hq (2*k)
      _ = F (q^2) q (2*k) * I (q^(2*k+2)) q := by rw [htail]
  have hsplit0 : I q q = (1-q)*I (q^2) q := by
    have hh := qPochhammerInfinity_eq_finite_mul_shift q q hq 1
    simpa only [I,pow_one,Upstream.finiteQPoch_succ,Upstream.finiteQPoch_zero,
      pow_zero,mul_one,one_mul,show q*q=q^2 by ring] using hh
  have hfin : F (q^2) q (2*k) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _
      (norm_q_pow_lt_one q hq 2 (by decide)) hq _
  have hinf : I (q^2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (norm_q_pow_lt_one q hq 2 (by decide)) hq
  have hratio : F q q k / F (q^2) q (2*k) * Entry_1_3_2.series a b q = 1-q := by
    rw [show F q q k / F (q^2) q (2*k) * Entry_1_3_2.series a b q =
      (F q q k * Entry_1_3_2.series a b q) / F (q^2) q (2*k) by ring]
    apply (div_eq_iff hfin).2
    apply mul_right_cancel₀ hinf
    calc
      _ = F (q^2) q (2*k) * (F q q k *
          (I (q^(2*k+2)) q * Entry_1_3_2.series a b q)) := by
            rw [hsplit2]
            ring
      _ = F (q^2) q (2*k) * (F q q k * I (q^(k+1)) q) := by
        rw [← hcross]
      _ = _ := by rw [← hsplit1,hsplit0]; ring
  let R : ℂ := weightedAlpha q alpha k * (F q q k / F (q^2) q (2*k))
  have hterm (s : ℕ) : doubleTerm q alpha k s =
      R * Entry_1_3_2.literalTerm a b q s := by
    have hsplitk := finiteQPoch_add q q k s
    have hsplitks := finiteQPoch_add (q^2) q (2*k) s
    have hpower : a^s * q^RNotesQseries.triangular s =
        (-1 : ℂ)^s * q^(RNotesQseries.triangular s+k*s) := by
      dsimp [a]
      rw [show -(q^k)=(-1 : ℂ)*q^k by ring,mul_pow,← pow_mul,pow_add]
      ring
    unfold doubleTerm
    dsimp only [R, weightedAlpha, F]
    rw [Entry_1_3_2.literalTerm,hA,hbq]
    rw [show Upstream.finiteQPoch (q^(k+1)) q s * a^s *
        q^RNotesQseries.triangular s =
        Upstream.finiteQPoch (q^(k+1)) q s *
          (a^s*q^RNotesQseries.triangular s) by ring,hpower]
    rw [hsplitk,hsplitks,show q*q^k=q^(k+1) by rw [pow_succ'],htail,
      triangular_add_two]
    simp only [pow_add]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  calc
    _ = ∑' s : ℕ, R * Entry_1_3_2.literalTerm a b q s := tsum_congr hterm
    _ = R * Entry_1_3_2.series a b q := by
      rw [tsum_mul_left,Entry_1_3_2.tsum_literalTerm_eq_series a b q ha]
    _ = _ := by
      dsimp only [R]
      rw [mul_assoc,hratio]
      ring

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
      (1-q) *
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
        ((1-q)) *
          weightedAlpha q alpha k := by
      apply tsum_congr
      exact row_eq_closed q hq hq0 alpha
    _ = _ := by rw [tsum_mul_left]

end RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey


