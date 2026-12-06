-- Prove2me | Definitions.hex_4d.hex_45.Def_RNotes_PartI_Chapter11_Entry_11_3_4
-- name    : RNotes_PartI_Chapter11_Entry_11_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:26:16.858294+00:00
-- url     : https://prove2.me/theorems/4d452d6d-46ad-56b5-a2fc-32022a259b56
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_3_4
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_3_4 of the rnote repository at 10f18208.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_1c.hex_84.Def_RNotes_PartI_Chapter11_Entry_11_3_2
import Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.3.4

Andrews--Berndt, printed p. 255, one-based PDF p. 259 (lost notebook p. 6,
where Ramanujan stated it incorrectly; this is the display printed in the book).
`H₆` is (11.3.2) (Lean: `H6`), `φ(q) = ∑_{n∈ℤ} q^{n^2}` (Lean: `phi`).

Transcription, `|q| < 1`:

  (11.3.8)  `∑_{n≥0} (-q;q)_{2n} q^n / ((q;q)_n (-q;q)_n) = H₆(q) / φ(-q)`.

Lean proposition: `Entry_11_3.entry04Corrected` of `Statements` (the name
refers to the book's correction of Ramanujan's notebook version; the Lean
statement is the book's printed display verbatim).

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i,
300 terms): residual `< 2e-40`.  Verdict: TRUE.  (Book proof: second Heine
iterate plus Slater (28); proof left open.)
-/

namespace RNotes.PartI.Chapter11.Entry_11_3_4

open RNotes.PartI.Chapter11.Entry_11_3

open RNotes
open RNotes.PartII.Chapter07.EulerExpansion
open scoped BigOperators

local notation "fp" => RNotes.Upstream.finiteQPoch
local notation "ip" => RNotes.qPochhammerInfinity

private lemma finite_zero_parameter (Q : ℂ) (n : ℕ) : fp 0 Q n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Upstream.finiteQPoch_succ, ih]

private lemma infinite_zero_parameter (Q : ℂ) : ip 0 Q = 1 := by
  simp [qPochhammerInfinity, qPochhammerFactor]

/-- Kernel for the zero-parameter confluent Heine step. The Euler
expansion is kept in product-tail form, so no singular parameter limit
is necessary. -/
private noncomputable def eulerKernel (z b Q : ℂ) (n k : ℕ) : ℂ :=
  qBinomialTerm z Q b n * eTerm Q (-1) k * (Q ^ n) ^ k

private lemma eulerKernel_summable (z b Q : ℂ)
    (hQ : ‖Q‖ < 1) (hb : ‖b‖ < 1) :
    Summable (Function.uncurry (eulerKernel z b Q)) := by
  obtain ⟨C, _, hC⟩ := inv_bound Q hQ
  have he : Summable (fun k : ℕ => ‖eTerm Q (-1) k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (eTerm_norm_le Q (-1) C hC)
      ((summable_tri ‖(-1 : ℂ)‖ Q (norm_nonneg _) hQ).mul_left C)
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖qBinomialTerm z Q b p.1‖ * ‖eTerm Q (-1) p.2‖) :=
    (qBinomialSeries_norm_summable z Q b hQ hb).mul_of_nonneg he
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, k⟩
  change ‖eulerKernel z b Q n k‖ ≤
    ‖qBinomialTerm z Q b n‖ * ‖eTerm Q (-1) k‖
  simp only [eulerKernel, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (pow_nonneg (norm_nonneg Q) n)
      (pow_le_one₀ (norm_nonneg Q) hQ.le))

private lemma eTerm_shift (Q : ℂ) (n k : ℕ) :
    eTerm Q (-(Q ^ n)) k = eTerm Q (-1) k * (Q ^ n) ^ k := by
  unfold eTerm
  rw [show -(Q ^ n) = (-1 : ℂ) * Q ^ n by ring, mul_pow]
  simp only [div_eq_mul_inv]
  ring

private lemma eulerKernel_row (z b Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    (∑' k : ℕ, eulerKernel z b Q n k) =
      qBinomialTerm z Q b n * ip ((-Q) * Q ^ n) Q := by
  calc
    (∑' k : ℕ, eulerKernel z b Q n k) =
        ∑' k : ℕ, qBinomialTerm z Q b n * eTerm Q (-(Q ^ n)) k := by
      apply tsum_congr
      intro k
      rw [eulerKernel, eTerm_shift]
      ring
    _ = qBinomialTerm z Q b n * eSeries Q (-(Q ^ n)) := by
      rw [eSeries, tsum_mul_left]
    _ = _ := by
      rw [eSeries_eq Q (-(Q ^ n)) hQ,
        show -(Q ^ n) * Q = (-Q) * Q ^ n by ring]

private lemma eulerKernel_column (z b Q : ℂ) (k : ℕ) :
    (∑' n : ℕ, eulerKernel z b Q n k) =
      eTerm Q (-1) k * qBinomialSeries z Q (b * Q ^ k) := by
  calc
    (∑' n : ℕ, eulerKernel z b Q n k) =
        ∑' n : ℕ, eTerm Q (-1) k * qBinomialTerm z Q (b * Q ^ k) n := by
      apply tsum_congr
      intro n
      have hpow : (Q ^ n) ^ k = (Q ^ k) ^ n := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm n k]
      unfold eulerKernel qBinomialTerm
      rw [hpow, mul_pow]
      ring
    _ = _ := by rw [qBinomialSeries, tsum_mul_left]

/-- Euler expansion followed by q-binomial summation, with the exchange
justified by absolute summability on the actual product index. -/
private lemma euler_tail_transform (z b Q : ℂ)
    (hQ : ‖Q‖ < 1) (hb : ‖b‖ < 1) (hzb : ‖z * b‖ < 1) :
    ip b Q * (∑' n : ℕ, qBinomialTerm z Q b n * ip ((-Q) * Q ^ n) Q) =
      ip (z * b) Q * (∑' k : ℕ, eTerm Q (-1) k * fp b Q k / fp (z * b) Q k) := by
  have hsum :
      (∑' n : ℕ, qBinomialTerm z Q b n * ip ((-Q) * Q ^ n) Q) =
        ∑' k : ℕ, eTerm Q (-1) k * qBinomialSeries z Q (b * Q ^ k) := by
    calc
      _ = ∑' n : ℕ, ∑' k : ℕ, eulerKernel z b Q n k :=
        tsum_congr fun n => (eulerKernel_row z b Q hQ n).symm
      _ = ∑' k : ℕ, ∑' n : ℕ, eulerKernel z b Q n k :=
        (eulerKernel_summable z b Q hQ hb).tsum_comm.symm
      _ = _ := tsum_congr fun k => eulerKernel_column z b Q k
  calc
    _ = ∑' k : ℕ, ip b Q *
        (eTerm Q (-1) k * qBinomialSeries z Q (b * Q ^ k)) := by
      rw [hsum, tsum_mul_left]
    _ = ∑' k : ℕ, ip (z * b) Q *
        (eTerm Q (-1) k * fp b Q k / fp (z * b) Q k) := by
      apply tsum_congr
      intro k
      have hbshift := RNotes.PartII.Chapter01.StandardHeine.norm_mul_pow_lt_one
        b Q hb hQ k
      have hzbshift := RNotes.PartII.Chapter01.StandardHeine.norm_mul_pow_lt_one
        (z * b) Q hzb hQ k
      have hbin := qBinomialTheorem z Q (b * Q ^ k) hQ hbshift
      have htail := qPochhammerInfinity_ne_zero_of_norm_lt_one
        (b * Q ^ k) Q hbshift hQ
      have hfinite := finiteQPoch_ne_zero_of_norm_lt_one (z * b) Q hzb hQ k
      rw [hbin, show z * (b * Q ^ k) = (z * b) * Q ^ k by ring,
        qPochhammerInfinity_eq_finite_mul_shift b Q hQ k,
        qPochhammerInfinity_eq_finite_mul_shift (z * b) Q hQ k]
      have hfinite' : fp (b * z) Q k ≠ 0 := by
        rw [mul_comm b z]
        exact hfinite
      field_simp [htail, hfinite] <;> ring_nf <;>
        simp only [mul_assoc, mul_inv_cancel₀ hfinite, mul_inv_cancel₀ hfinite', mul_one]
    _ = _ := by rw [tsum_mul_left]

/-- The first standard Heine transformation at c = 0, followed by the
Euler-tail step, in the precise normalization of the printed entry. -/
private lemma source_heine (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ip q (q ^ 2) *
        (∑' n : ℕ, poch (-q) q (2 * n) * q ^ n /
          (poch q q n * poch (-q) q n)) =
      ip (-(q ^ 3)) (q ^ 2) *
        (∑' n : ℕ, eTerm (q ^ 2) (-1) n * fp (-(q ^ 2)) (q ^ 2) n /
          fp (-(q ^ 3)) (q ^ 2) n) := by
  have hQ : ‖q ^ 2‖ < 1 :=
    Entry_11_3_1.norm_pow_lt_one_of_disk q hq 2 (by norm_num)
  have hb : ‖-(q ^ 2)‖ < 1 := by simpa only [norm_neg] using hQ
  have hzb : ‖q * -(q ^ 2)‖ < 1 := by
    rw [show q * -(q ^ 2) = -(q ^ 3) by ring, norm_neg]
    exact Entry_11_3_1.norm_pow_lt_one_of_disk q hq 3 (by norm_num)
  have hleft :
      RNotes.PartII.Chapter01.StandardHeine.extendedLeftSeries
          (-q) (-(q ^ 2)) 0 (q ^ 2) q =
        ∑' n : ℕ, poch (-q) q (2 * n) * q ^ n /
          (poch q q n * poch (-q) q n) := by
    unfold RNotes.PartII.Chapter01.StandardHeine.extendedLeftSeries
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter01.StandardHeine.extendedLeftTerm,
      zero_mul, infinite_zero_parameter, mul_one,
      Entry_11_3_1.poch_eq_finiteQPoch, finiteQPoch_mul_neg]
    rw [finiteQPoch_even_odd (-q) q n,
      show (-q) * q = -(q ^ 2) by ring]
    simp only [div_eq_mul_inv]
    ring
  have hright :
      RNotes.PartII.Chapter01.StandardHeine.extendedRightSeries
          (-q) (-(q ^ 2)) 0 (q ^ 2) q =
        ∑' n : ℕ, qBinomialTerm q (q ^ 2) (-(q ^ 2)) n *
          ip ((-(q ^ 2)) * (q ^ 2) ^ n) (q ^ 2) := by
    unfold RNotes.PartII.Chapter01.StandardHeine.extendedRightSeries
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter01.StandardHeine.extendedRightTerm,
      zero_div, finite_zero_parameter, one_mul, qBinomialTerm,
      qBinomialCoefficient, show (-q) * q = -(q ^ 2) by ring]
  have h := RNotes.PartII.Chapter01.StandardHeine.transformation_extended
    (-q) (-(q ^ 2)) 0 (q ^ 2) q hQ hb
    (neg_ne_zero.mpr (pow_ne_zero 2 hq0)) hq
  rw [hleft, hright, euler_tail_transform q (-(q ^ 2)) (q ^ 2) hQ hb hzb,
    show q * -(q ^ 2) = -(q ^ 3) by ring] at h
  exact h

private lemma eTerm_neg_one (q : ℂ) (n : ℕ) :
    eTerm (q ^ 2) (-1) n =
      (-q) ^ (n * (n + 1)) / fp (q ^ 2) (q ^ 2) n := by
  have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hp : (q ^ 2) ^ (n * (n + 1) / 2) = (-q) ^ (n * (n + 1)) := by
    calc
      (q ^ 2) ^ (n * (n + 1) / 2) =
          ((-q) ^ 2) ^ (n * (n + 1) / 2) := by
        rw [show (-q) ^ 2 = q ^ 2 by ring]
      _ = _ := by rw [← pow_mul, htri]
  have hsign : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  unfold eTerm
  rw [hp]
  calc
    _ = ((-1 : ℂ) ^ n * (-1) ^ n) * (-q) ^ (n * (n + 1)) /
        fp (q ^ 2) (q ^ 2) n := by ring
    _ = _ := by rw [hsign, one_mul]

/-- The transformed sum is (1+q) times the exact left side of (11.3.5)
at the base -q, not an unproved Slater identity. -/
private lemma transformed_eq_entry02 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, eTerm (q ^ 2) (-1) n * fp (-(q ^ 2)) (q ^ 2) n /
        fp (-(q ^ 3)) (q ^ 2) n) =
      (1 + q) * (∑' n : ℕ, poch (-((-q) ^ 2)) ((-q) ^ 2) n *
        (-q) ^ (n * (n + 1)) / poch (-q) (-q) (2 * n + 1)) := by
  have hQ : ‖q ^ 2‖ < 1 :=
    Entry_11_3_1.norm_pow_lt_one_of_disk q hq 2 (by norm_num)
  have h3 : ‖-(q ^ 3)‖ < 1 := by
    rw [norm_neg]
    exact Entry_11_3_1.norm_pow_lt_one_of_disk q hq 3 (by norm_num)
  have hplus : 1 + q ≠ 0 := by
    intro hh
    have he : q = -1 := by linear_combination hh
    rw [he, norm_neg, norm_one] at hq
    exact (lt_irrefl 1) hq
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hden : fp (-q) (-q) (2 * n + 1) =
      (1 + q) * fp (q ^ 2) (q ^ 2) n * fp (-(q ^ 3)) (q ^ 2) n := by
    rw [finiteQPoch_succ_head, finiteQPoch_even_odd,
      show (-q) * (-q) = q ^ 2 by ring,
      show (-q) ^ 2 = q ^ 2 by ring,
      show q ^ 2 * (-q) = -(q ^ 3) by ring]
    ring
  have hE := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  have hD := finiteQPoch_ne_zero_of_norm_lt_one (-(q ^ 3)) (q ^ 2) h3 hQ n
  rw [eTerm_neg_one, Entry_11_3_1.poch_eq_finiteQPoch,
    Entry_11_3_1.poch_eq_finiteQPoch,
    show (-q) ^ 2 = q ^ 2 by ring, hden]
  field_simp [hplus, hE, hD] <;> ring

/-- (11.3.8). -/
theorem entry_11_3_4 (q : ℂ) : entry04Corrected q := by
  unfold entry04Corrected
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    rw [tsum_eq_single 0]
    · simp [poch, H6, qPochhammerInfinity, qPochhammerFactor,
        Entry_11_3_2_Proof.phi_eq_theta, ramanujanTheta_right_zero]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp
  · have hQ : ‖q ^ 2‖ < 1 :=
      Entry_11_3_1.norm_pow_lt_one_of_disk q hq 2 (by norm_num)
    have hA : ip q (q ^ 2) ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ
    have h := source_heine q hq hq0
    have hentry := Entry_11_3_2.entry_11_3_2 (-q)
    unfold entry02 at hentry
    have hs := hentry (show printedDomain (-q) from by
      change ‖-q‖ < 1
      simpa only [norm_neg] using hq)
    rw [transformed_eq_entry02 q hq, hs, neg_neg,
      show (-q) ^ 2 = q ^ 2 by ring] at h
    have hstep : ip (-q) (q ^ 2) =
        (1 + q) * ip (-(q ^ 3)) (q ^ 2) := by
      simpa only [sub_neg_eq_add, show (-q) * q ^ 2 = -(q ^ 3) by ring] using
        qPochhammerInfinity_one_step (-q) (q ^ 2) hQ
    have heq : ip q (q ^ 2) *
        (∑' n : ℕ, poch (-q) q (2 * n) * q ^ n /
          (poch q q n * poch (-q) q n)) =
        ip (-q) (q ^ 2) * (H6 q / phi (-(q ^ 2))) := by
      calc
        _ = ip (-(q ^ 3)) (q ^ 2) *
            ((1 + q) * (H6 q / phi (-(q ^ 2)))) := h
        _ = _ := by rw [hstep]; ring
    calc
      _ = (ip (-q) (q ^ 2) / ip q (q ^ 2)) *
          (H6 q / phi (-(q ^ 2))) := by
        apply mul_left_cancel₀ hA
        calc
          _ = ip (-q) (q ^ 2) * (H6 q / phi (-(q ^ 2))) := heq
          _ = _ := by field_simp [hA] <;> ring
      _ = _ := by
        rw [Entry_11_3_2_Proof.phi_eq_theta (-(q ^ 2)),
          Entry_11_3_2_Proof.phi_eq_theta (-q)]
        change (ip (-q) (q ^ 2) / ip q (q ^ 2)) *
          (H6 q / RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg (q ^ 2)) =
            H6 q / RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q
        rw [RNotes.PartII.Chapter01.Entry_1_7_13.productRatio_eq_phiRatio q hq]
        have hφq := RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq
        have hφQ := RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hQ
        field_simp [hφq, hφQ] <;> ring

end RNotes.PartI.Chapter11.Entry_11_3_4


