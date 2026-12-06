-- Prove2me | Definitions.hex_ed.hex_9a.Def_RNotes_PartI_Chapter09_Entry_9_2_4
-- name    : RNotes_PartI_Chapter09_Entry_9_2_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:50:25.778386+00:00
-- url     : https://prove2.me/theorems/ed9a7ab3-c517-5792-a3de-8880fa72479c
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_2_4
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_2_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_2_4 of the rnote repository at 70aab5fc.

import Definitions.hex_71.hex_f5.Def_RNotes_PartI_Chapter09_Entry_9_2_5

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.2.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 225,
one-based PDF p. 231 (lost notebook p. 36).

Entry 9.2.4 (9.2.6):

    ∑_{n ≥ 0} (-1)^n a^{2n} q^{n^2} / (a^2q^2;q^2)_n
      = 1 - a ∑_{n ≥ 1} a^n q^n / (-aq;q)_n.

Hypotheses: `|q| < 1` (chapter convention) and `|aq| < 1`.  The latter is
the convergence condition of the right series (its terms are
`(aq)^n/(-aq;q)_n`); under it every printed denominator is automatically
nonzero.

Numerical check (mpmath, complex points with `|aq| < 1`): residuals
`< 1e-40` at the fast points; the slow point (`|aq| ≈ 0.86`) is
truncation-limited and re-checked with more terms (see report).
Verdict: TRUE.

Proof.  The book's proof sets `τ = a`, `β = -aq`, `α = 0` in (9.1.1); that
needs `|a| < 1`, which is stronger than the convergence condition
`|aq| < 1`.  We instead use Rogers--Fine with `α = 0`, `β = -aq`, `τ = aq`,
which yields, with `c_n` the left summand,

    ∑_{n ≥ 0} (aq)^n/(-aq;q)_n = ∑_{n ≥ 0} c_n q^n / (1 - a q^{n+1}),

and then the telescoping identity
`c_n (1 + a q^n) - c_{n+1} (1 + a q^{n+1}) = c_n + a c_n q^n/(1 - a q^{n+1})`.
This proves the entry on the full convergence domain `|aq| < 1`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_2_4

open RNotes
open RNotes.PartII.Chapter01
open RNotes.PartI.Chapter09.Entry_9_3_3
open RNotes.PartI.Chapter09.Entry_9_2_5
open Filter
open scoped Topology

noncomputable section

/-- The left summand `c_n` of (9.2.6). -/
noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n ^ 2) /
    Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n

/-- The inner summand `a^n q^n / (-aq;q)_n` of the right side. -/
noncomputable def literalInnerTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ n / Upstream.finiteQPoch (-a * q) q n

/-- Entry 9.2.4, equation (9.2.6), verbatim; the inner sum runs over
`n ≥ 1`. -/
def literalStatement (a q : ℂ) : Prop :=
  ∑' n : ℕ, literalLeftTerm a q n =
    1 - a * ∑' n : ℕ, literalInnerTerm a q (n + 1)

/-- The Rogers--Fine transformed summand `c_n q^n / (1 - a q^{n+1})`. -/
noncomputable def dTerm (a q : ℂ) (n : ℕ) : ℂ :=
  literalLeftTerm a q n * q ^ n / (1 - a * q * q ^ n)

/-- The telescoping sequence `e_n = c_n (1 + a q^n)`. -/
noncomputable def eTerm (a q : ℂ) (n : ℕ) : ℂ :=
  literalLeftTerm a q n * (1 + a * q ^ n)

theorem small (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (k : ℕ) :
    ‖a * q * q ^ k‖ < 1 := by
  rw [norm_mul]
  calc ‖a * q‖ * ‖q ^ k‖ ≤ ‖a * q‖ * 1 := by
        gcongr; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
    _ < 1 := by rw [mul_one]; exact haq

theorem one_sub_ne_zero (x : ℂ) (hx : ‖x‖ < 1) : (1 - x) ≠ 0 := by
  intro h; have : x = 1 := by linear_combination -h
  rw [this, norm_one] at hx; exact lt_irrefl _ hx

theorem leftDen_eq (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n =
      Upstream.finiteQPoch (a * q) q n * Upstream.finiteQPoch (-a * q) q n := by
  rw [show a ^ 2 * q ^ 2 = (a * q) ^ 2 by ring, poch_sq, show -(a * q) = -a * q by ring]

theorem literalLeftTerm_succ (a q : ℂ) (n : ℕ) :
    literalLeftTerm a q (n + 1) = literalLeftTerm a q n *
      (-(a ^ 2) * q ^ (2 * n + 1) / (1 - a ^ 2 * q ^ 2 * (q ^ 2) ^ n)) := by
  rw [literalLeftTerm, literalLeftTerm, Upstream.finiteQPoch_succ,
    div_mul_div_comm, show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring,
    show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_add, pow_succ (-1 : ℂ)]
  ring

theorem literalLeftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (literalLeftTerm a q) := by
  refine Entry_9_2_1.summable_of_mul_ratio_tendsto_zero (literalLeftTerm_succ a q) ?_
  have hq2 := norm_pow_lt_one q hq 2 (by norm_num)
  have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2
  have hnum : Tendsto (fun n : ℕ => -(a ^ 2) * q ^ (2 * n + 1)) atTop (𝓝 0) := by
    have := (h0.mul_const q).const_mul (-(a ^ 2))
    simpa [pow_succ, pow_mul] using this
  have hden : Tendsto (fun n : ℕ => 1 - a ^ 2 * q ^ 2 * (q ^ 2) ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (h0.const_mul (a ^ 2 * q ^ 2))
  first | exact hnum.div hden one_ne_zero | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hnum.div hden one_ne_zero

theorem leftTerm_eq (a q : ℂ) (n : ℕ) :
    RogersFine.leftTerm 0 (-a * q) q (a * q) n = literalInnerTerm a q n := by
  rw [RogersFine.leftTerm, literalInnerTerm, Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

theorem affine_zero (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (-a * q) (0 * (a * q) * q) q n = (-a * q) ^ n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ, ih, pow_succ]
      ring

theorem rightTerm_eq (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (n : ℕ) :
    RogersFine.rightTerm 0 (-a * q) q (a * q) n = (1 - a * q) * dTerm a q n := by
  have hA : Upstream.finiteQPoch (a * q) q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ (by simpa using small a q hq haq 0) hq n
  have hC : Upstream.finiteQPoch (-a * q) q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _
      (by rw [neg_mul, norm_neg]; simpa using small a q hq haq 0) hq n
  have hB : Upstream.finiteQPoch (a * q * q) q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ (by simpa using small a q hq haq 1) hq n
  have he : (1 - a * q * q ^ n) ≠ 0 := one_sub_ne_zero _ (small a q hq haq n)
  have hrel := poch_shift_rel (a * q) q n
  rw [RogersFine.rightTerm, RogersFine.coreTerm, RogersFine.coreNumerator,
    RogersFine.coreDenominator, RogersFine.homogeneousPochhammer, affine_zero,
    dTerm, literalLeftTerm, leftDen_eq, Entry_1_3_2.finiteQPoch_zero_parameter]
  have hexp : (-a * q) ^ n * (a * q) ^ n * q ^ (n * (n - 1)) =
      (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n ^ 2) * q ^ n := by
    have hn : n ^ 2 = n * (n - 1) + n := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hn, two_mul, pow_add, pow_add, mul_pow, mul_pow, neg_pow]
    ring
  simp only [zero_mul, sub_zero, mul_one, one_mul]
  rw [hexp]
  generalize Upstream.finiteQPoch (a * q) q n = A at hA hrel ⊢
  generalize Upstream.finiteQPoch (-a * q) q n = C at hC ⊢
  generalize Upstream.finiteQPoch (a * q * q) q n = B at hB hrel ⊢
  generalize (1 - a * q * q ^ n) = e at he hrel ⊢
  field_simp
  linear_combination (a ^ (2 * n) * q ^ (n ^ 2) * q ^ n) * hrel

theorem telescope (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (n : ℕ) :
    eTerm a q n - eTerm a q (n + 1) = literalLeftTerm a q n + a * dTerm a q n := by
  have he : (1 - a * q * q ^ n) ≠ 0 := one_sub_ne_zero _ (small a q hq haq n)
  have hf : (1 + a * q * q ^ n) ≠ 0 := by
    have := one_sub_ne_zero (-(a * q * q ^ n)) (by rw [norm_neg]; exact small a q hq haq n)
    simpa using this
  rw [eTerm, eTerm, literalLeftTerm_succ, dTerm,
    show q ^ (2 * n + 1) = q * q ^ n * q ^ n by ring, pow_succ q n,
    show (q ^ 2) ^ n = q ^ n * q ^ n by rw [← pow_mul, mul_comm, pow_mul, sq]]
  generalize literalLeftTerm a q n = c
  generalize q ^ n = x at he hf ⊢
  have hg : 1 - a ^ 2 * q ^ 2 * (x * x) ≠ 0 := by
    rw [show 1 - a ^ 2 * q ^ 2 * (x * x) = (1 - a * q * x) * (1 + a * q * x) by ring]
    exact mul_ne_zero he hf
  have hu := inv_mul_cancel₀ he
  have hv := inv_mul_cancel₀ hg
  simp only [div_eq_mul_inv]
  generalize (1 - a * q * x)⁻¹ = u at hu ⊢
  generalize (1 - a ^ 2 * q ^ 2 * (x * x))⁻¹ = v at hv ⊢
  linear_combination (c * a * x) * (-(a * q * x) * v * (1 + a * q * x) - 1) * hu +
    (c * a * x) * (a * q * x) * u * hv

/-! ## Entry 9.2.4 -/

theorem identity (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    literalStatement a q := by
  have hc := literalLeftTerm_summable a q hq
  have hcq : Summable fun n => literalLeftTerm a q n * (a * q ^ n) := by
    refine Summable.of_norm_bounded (g := fun n => ‖literalLeftTerm a q n‖ * ‖a‖)
      (hc.norm.mul_right _) (fun n => ?_)
    rw [norm_mul, norm_mul, norm_pow]
    have : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    calc ‖literalLeftTerm a q n‖ * (‖a‖ * ‖q‖ ^ n)
        ≤ ‖literalLeftTerm a q n‖ * (‖a‖ * 1) := by gcongr
      _ = ‖literalLeftTerm a q n‖ * ‖a‖ := by ring
  have hE : Summable (eTerm a q) := by
    have := hc.add hcq
    refine this.congr (fun n => ?_)
    rw [eTerm]; ring
  have hE1 : Summable fun n => eTerm a q (n + 1) := (summable_nat_add_iff 1).mpr hE
  have hd : Summable fun n => a * dTerm a q n := by
    have := (hE.sub hE1).sub hc
    refine this.congr (fun n => ?_)
    rw [telescope a q hq haq n]; ring
  -- Rogers--Fine
  have hb : RogersFine.DenominatorAdmissible (-a * q) q := fun n =>
    finiteQPoch_ne_zero_of_norm_lt_one _ _
      (by rw [neg_mul, norm_neg]; exact haq) hq n
  have hRF := RogersFine.identity 0 (-a * q) q (a * q) ⟨hq, haq⟩ hb
  rw [RogersFine.statement, RogersFine.leftSeries, RogersFine.rightSeries,
    tsum_congr (rightTerm_eq a q hq haq), tsum_mul_left,
    tsum_congr (leftTerm_eq a q)] at hRF
  have hS : ∑' n, literalInnerTerm a q n = ∑' n, dTerm a q n :=
    mul_left_cancel₀ (one_sub_ne_zero _ haq) hRF
  have hinner : Summable (literalInnerTerm a q) := by
    have := RogersFine.leftTerm_summable 0 (-a * q) q (a * q) ⟨hq, haq⟩ hb
    exact this.congr (leftTerm_eq a q)
  have hshift : ∑' n, literalInnerTerm a q (n + 1) = ∑' n, literalInnerTerm a q n - 1 := by
    rw [hinner.tsum_eq_zero_add]
    simp [literalInnerTerm]
  -- telescoping
  have htel : ∑' n, (eTerm a q n - eTerm a q (n + 1)) = 1 + a := by
    rw [hE.tsum_sub hE1, hE.tsum_eq_zero_add]
    simp [eTerm, literalLeftTerm]
  have hsum : ∑' n, (eTerm a q n - eTerm a q (n + 1)) =
      ∑' n, literalLeftTerm a q n + a * ∑' n, dTerm a q n := by
    rw [tsum_congr (telescope a q hq haq), hc.tsum_add hd, tsum_mul_left]
  rw [literalStatement, hshift, hS]
  linear_combination htel.symm.trans hsum |>.symm

end

end RNotes.PartI.Chapter09.Entry_9_2_4


