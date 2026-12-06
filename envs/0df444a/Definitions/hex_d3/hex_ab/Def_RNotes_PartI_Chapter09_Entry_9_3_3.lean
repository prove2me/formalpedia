-- Prove2me | Definitions.hex_d3.hex_ab.Def_RNotes_PartI_Chapter09_Entry_9_3_3
-- name    : RNotes_PartI_Chapter09_Entry_9_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:48:41.468651+00:00
-- url     : https://prove2.me/theorems/d3ab81a1-599a-5bd1-bdf9-2095f3be9261
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_3_3
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_3_3 of the rnote repository at 70aab5fc.

import Definitions.hex_4b.hex_bd.Def_RNotes_PartI_Chapter09_Entry_9_2_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.3.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 229,
one-based PDF p. 235 (lost notebook p. 13).

Entry 9.3.3 (9.3.6):

    ∑_{n ≥ 0} (q;q^2)_n q^n / (-q;q^2)_{n+1} = ∑_{n ≥ 0} (-1)^n q^{2n(n+1)},

for `|q| < 1` (chapter convention).

Numerical check (mpmath, three generic complex `q`): residuals `< 1e-35`.
Verdict: TRUE.

Proof (as in the book): Rogers--Fine (9.1.1) with `q → q^2`, `α = τ = q`,
`β = -q^3`, divided by `1 + q`.  The "enormous amount of simplification"
reduces to `(q;q^2)_n (1 - q^{2n+1}) = (1-q)(q^3;q^2)_n` and
`(-q;q^2)_n (1 + q^{2n+1}) = (1+q)(-q^3;q^2)_n`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_3_3

open RNotes
open RNotes.PartII.Chapter01
open Filter
open scoped Topology

noncomputable section

noncomputable def literalLeftTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n * q ^ n /
    Upstream.finiteQPoch (-q) (q ^ 2) (n + 1)

noncomputable def literalRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (2 * n * (n + 1))

/-- Entry 9.3.3, equation (9.3.6), verbatim. -/
def literalStatement (q : ℂ) : Prop :=
  ∑' n : ℕ, literalLeftTerm q n = ∑' n : ℕ, literalRightTerm q n

/-! ## Finite product bookkeeping -/

theorem poch_succ_left (x Q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x Q (n + 1) = (1 - x) * Upstream.finiteQPoch (x * Q) Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih, Upstream.finiteQPoch_succ, pow_succ]
      ring

theorem poch_shift_rel (x Q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x Q n * (1 - x * Q ^ n) =
      (1 - x) * Upstream.finiteQPoch (x * Q) Q n := by
  rw [← Upstream.finiteQPoch_succ, poch_succ_left]

theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk

theorem affine_specialization (q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (-q ^ 3) (q * q * q ^ 2) (q ^ 2) n =
      (-q ^ 3) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ, ih, Upstream.finiteQPoch_succ, pow_succ]
      ring

theorem exponent_identity (n : ℕ) :
    n + 3 * n + 2 * (n * (n - 1)) = 2 * n * (n + 1) := by
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

theorem rightTerm_eq (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RogersFine.rightTerm q (-q ^ 3) (q ^ 2) q n =
      (1 - q) * (1 + q) * literalRightTerm q n := by
  have hB : Upstream.finiteQPoch (q ^ 3) (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ (norm_pow_lt_one q hq 3 (by norm_num))
      (norm_pow_lt_one q hq 2 (by norm_num)) n
  have hE : Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _
      (by rw [norm_neg]; exact norm_pow_lt_one q hq 3 (by norm_num))
      (norm_pow_lt_one q hq 2 (by norm_num)) n
  have hA := poch_shift_rel q (q ^ 2) n
  have hC := poch_shift_rel (-q) (q ^ 2) n
  rw [show q * q ^ 2 = q ^ 3 by ring] at hA
  rw [show -q * q ^ 2 = -q ^ 3 by ring] at hC
  rw [RogersFine.rightTerm, RogersFine.coreTerm, RogersFine.coreNumerator,
    RogersFine.coreDenominator, RogersFine.homogeneousPochhammer,
    affine_specialization, literalRightTerm, show q * q ^ 2 = q ^ 3 by ring]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hE hB)]
  have hexp : (q ^ 2) ^ (n * (n - 1)) * q ^ n * q ^ (3 * n) =
      q ^ (2 * n * (n + 1)) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← exponent_identity n]
    ring_nf
  have hsplit : (1 - q * q * (q ^ 2) ^ (2 * n)) =
      (1 - q * (q ^ 2) ^ n) * (1 - -q * (q ^ 2) ^ n) := by ring
  rw [hsplit, neg_pow (q ^ 3), ← hexp]
  linear_combination
    ((-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n - 1)) * q ^ n * q ^ (3 * n)) *
      ((Upstream.finiteQPoch (-q) (q ^ 2) n * (1 - -q * (q ^ 2) ^ n)) * hA +
        (1 - q) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) n * hC)

theorem leftTerm_eq (q : ℂ) (n : ℕ) :
    literalLeftTerm q n =
      RogersFine.leftTerm q (-q ^ 3) (q ^ 2) q n / (1 + q) := by
  rw [literalLeftTerm, RogersFine.leftTerm, poch_succ_left,
    show -q * q ^ 2 = -q ^ 3 by ring]
  simp only [sub_neg_eq_add]
  field_simp

/-! ## Entry 9.3.3 -/

theorem identity (q : ℂ) (hq : ‖q‖ < 1) : literalStatement q := by
  have h1q : (1 - q) ≠ 0 := by
    intro h; have : q = 1 := by linear_combination -h
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  have h1q' : (1 + q) ≠ 0 := by
    intro h; have : q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hq; exact lt_irrefl _ hq
  have hb : RogersFine.DenominatorAdmissible (-q ^ 3) (q ^ 2) := fun n =>
    finiteQPoch_ne_zero_of_norm_lt_one _ _
      (by rw [norm_neg]; exact norm_pow_lt_one q hq 3 (by norm_num))
      (norm_pow_lt_one q hq 2 (by norm_num)) n
  have h := RogersFine.identity q (-q ^ 3) (q ^ 2) q
    ⟨norm_pow_lt_one q hq 2 (by norm_num), hq⟩ hb
  rw [RogersFine.statement, RogersFine.leftSeries, RogersFine.rightSeries,
    tsum_congr (rightTerm_eq q hq), tsum_mul_left] at h
  rw [literalStatement, tsum_congr (leftTerm_eq q), tsum_div_const]
  rw [div_eq_iff h1q']
  apply mul_left_cancel₀ h1q
  linear_combination h

end

end RNotes.PartI.Chapter09.Entry_9_3_3


