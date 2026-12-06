-- Prove2me | Definitions.hex_c6.hex_d6.Def_RNotes_PartI_Chapter09_Entry_9_2_3
-- name    : RNotes_PartI_Chapter09_Entry_9_2_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:49:27.527609+00:00
-- url     : https://prove2.me/theorems/c6d6dee7-185e-51d3-a247-56063bda0c49
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_2_3
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_2_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_2_3 of the rnote repository at 70aab5fc.

import Definitions.hex_78.hex_7b.Def_RNotes_PartI_Chapter09_Entry_9_2_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.2.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 225,
one-based PDF p. 231 (lost notebook p. 41).

With `φ(a) = ∑_{n ≥ 0} a^n q^{n(n+1)/2}/(bq;q)_n` as in (9.2.1),
Entry 9.2.3 (9.2.5) reads

    φ(a) = 1 + ∑_{n ≥ 1} (-aq/b;q)_{n-1} a^n b^{n-1} q^{n(3n-1)/2} (1 + a q^{2n})
                           / (bq;q)_n.

Hypotheses: `|q| < 1`, every printed denominator `(bq;q)_n` nonzero, and
`b ≠ 0` (the printed quotient `-aq/b` requires it).

Numerical check (mpmath, three generic complex points `(a,b,q)`):
residuals `< 1e-40`.  Verdict: TRUE.

Proof.  The book combines Entries 9.2.1 and 9.2.2 at `a/q` and divides by
`b + a`.  To avoid both the division by `b + a` and the hypothesis `q ≠ 0`,
we instead derive (9.2.5) from (9.2.4) by a termwise rearrangement.  Write
`U_n = ∏_{k<n}(b + a q^{k+1}) a^n q^{n(3n+1)/2}/(bq;q)_n`, so (9.2.4) is
`φ(a) = ∑ U_n (1 + a q^{2n+1})`.  The `(m+1)`-st summand `V_m` of (9.2.5)
satisfies `V_m = U_m a q^{2m+1} + U_{m+1}`, and `U_0 = 1`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_2_3

open RNotes
open RNotes.PartII.Chapter01
open RNotes.PartI.Chapter09.Entry_9_2_1
open RNotes.PartI.Chapter09.Entry_9_2_2
open Filter
open scoped Topology

noncomputable section

/-- The printed `n`-th summand of (9.2.5) (used for `n ≥ 1`). -/
noncomputable def literalTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q / b) q (n - 1) * a ^ n * b ^ (n - 1) *
      q ^ (n * (3 * n - 1) / 2) * (1 + a * q ^ (2 * n)) /
    Upstream.finiteQPoch (b * q) q n

/-- Entry 9.2.3, equation (9.2.5), verbatim; the sum runs over `n ≥ 1`. -/
def literalStatement (a b q : ℂ) : Prop :=
  phi b q a = 1 + ∑' n : ℕ, literalTerm a b q (n + 1)

/-- The common factor `U_n`. -/
noncomputable def uTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer b (-a * q) q n * a ^ n *
      q ^ (n * (3 * n + 1) / 2) /
    Upstream.finiteQPoch (b * q) q n

theorem exp_pent (m : ℕ) :
    m * (3 * m + 1) / 2 = m * (m + 1) / 2 + m * m := by
  rw [show m * (3 * m + 1) = m * (m + 1) + m * m * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

theorem exp_left (m : ℕ) :
    (m + 1) * (3 * (m + 1) - 1) / 2 =
      m * (m + 1) / 2 + (m * m + 2 * m + 1) := by
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega,
    show (m + 1) * (3 * m + 2) = m * (m + 1) + (m * m + 2 * m + 1) * 2 by
      ring,
    Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

theorem exp_right (m : ℕ) :
    (m + 1) * (3 * (m + 1) + 1) / 2 =
      m * (m + 1) / 2 + (m * m + 3 * m + 2) := by
  rw [show (m + 1) * (3 * (m + 1) + 1) =
      m * (m + 1) + (m * m + 3 * m + 2) * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

theorem uTerm_succ (a b q : ℂ) (m : ℕ) :
    uTerm a b q (m + 1) = uTerm a b q m *
      ((b + a * q ^ (m + 1)) * a * q ^ (3 * m + 2) /
        (1 - b * q * q ^ m)) := by
  rw [uTerm, uTerm, Entry_1_6_1.affinePochhammer_succ,
    Upstream.finiteQPoch_succ, exp_right, exp_pent, div_mul_div_comm]
  congr 1
  rw [pow_add, pow_add, pow_add]
  ring

theorem uTerm_summable (a b q : ℂ) (hq : printedDomain q) :
    Summable (uTerm a b q) := by
  refine summable_of_mul_ratio_tendsto_zero (uTerm_succ a b q) ?_
  have h1 := tendsto_pow_succ_zero q hq
  have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hnum : Tendsto (fun m : ℕ =>
      (b + a * q ^ (m + 1)) * a * q ^ (3 * m + 2)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun m : ℕ => q ^ (3 * m + 2)) atTop (𝓝 0) := by
      have := (h0.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 3))).mul_const
        (q ^ 2)
      simpa [Function.comp_def, pow_add, pow_mul] using this
    have := ((tendsto_const_nhds (x := b)).add (h1.const_mul a)).mul_const a |>.mul h3
    simpa using this
  have hden : Tendsto (fun n : ℕ => 1 - b * q * q ^ n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 - b * q ^ (n + 1)) atTop (𝓝 (1 - b * 0)) :=
      tendsto_const_nhds.sub (h1.const_mul b)
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
  first | exact hnum.div hden one_ne_zero | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hnum.div hden one_ne_zero

theorem homogeneousRightTerm_eq (a b q : ℂ) (n : ℕ) :
    homogeneousRightTerm a b q n =
      uTerm a b q n + uTerm a b q n * (a * q ^ (2 * n + 1)) := by
  rw [homogeneousRightTerm, uTerm]
  ring

theorem literalTerm_eq (a b q : ℂ) (hden : DenominatorAdmissible b q)
    (hb : b ≠ 0) (m : ℕ) :
    literalTerm a b q (m + 1) =
      uTerm a b q m * (a * q ^ (2 * m + 1)) + uTerm a b q (m + 1) := by
  have hne : (1 - b * q * q ^ m) ≠ 0 := by
    intro h0
    apply hden (m + 1)
    rw [Upstream.finiteQPoch_succ, h0, mul_zero]
  have hD := hden m
  rw [literalTerm, uTerm, uTerm, Entry_1_6_1.affinePochhammer_succ,
    Upstream.finiteQPoch_succ, exp_left, exp_right, exp_pent,
    Entry_9_2_2.affine_eq_literal a b q hb]
  simp only [Nat.add_sub_cancel]
  rw [pow_add, pow_add, pow_add]
  generalize Upstream.finiteQPoch (b * q) q m = D at hD ⊢
  generalize Upstream.finiteQPoch (-a * q / b) q m = F
  generalize he : (1 - b * q * q ^ m) = e at hne ⊢
  field_simp
  rw [← he]
  ring

/-! ## Entry 9.2.3 -/

theorem identity (a b q : ℂ) (hq : printedDomain q)
    (hden : DenominatorAdmissible b q) (hb : b ≠ 0) :
    literalStatement a b q := by
  have hU := uTerm_summable a b q hq
  have hUq : Summable fun n : ℕ => uTerm a b q n * (a * q ^ (2 * n + 1)) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n => ‖uTerm a b q n‖ * (‖a‖ * ‖q‖)) (hU.norm.mul_right _) ?_
    refine Eventually.of_forall fun n => ?_
    rw [norm_mul, norm_mul, norm_pow]
    have hq1 : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq.le)
    show ‖uTerm a b q n‖ * (‖a‖ * ‖q‖ ^ (2 * n + 1)) ≤
      ‖uTerm a b q n‖ * (‖a‖ * ‖q‖)
    gcongr
  have hU1 : Summable fun n : ℕ => uTerm a b q (n + 1) :=
    (summable_nat_add_iff 1).mpr hU
  rw [literalStatement, Entry_9_2_2.homogeneousIdentity a b q hq hden,
    homogeneousRightSeries, tsum_congr (homogeneousRightTerm_eq a b q),
    tsum_congr (literalTerm_eq a b q hden hb),
    hU.tsum_add hUq, hUq.tsum_add hU1, hU.tsum_eq_zero_add]
  have h0 : uTerm a b q 0 = 1 := by
    simp [uTerm, Entry_1_6_1.affinePochhammer]
  rw [h0]
  ring

end

end RNotes.PartI.Chapter09.Entry_9_2_3


