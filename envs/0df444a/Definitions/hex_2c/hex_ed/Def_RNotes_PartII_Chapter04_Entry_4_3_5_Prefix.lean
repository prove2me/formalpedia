-- Prove2me | Definitions.hex_2c.hex_ed.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Prefix
-- name    : RNotes_PartII_Chapter04_Entry_4_3_5_Prefix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:19:10.907964+00:00
-- url     : https://prove2.me/theorems/2cedea6d-05e1-5fd0-ad03-5b96f6c1d44b
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_5_Prefix
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_5_Prefix` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_5_Prefix of the rnote repository at ff7e780a.

import Definitions.hex_2d.hex_aa.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Analytic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.5: the pre-final Bailey-limit normalization

After Bailey's formula (4.1.5) is specialized by sending the old parameters
`B` and `rho2` to infinity, then replacing `a` by `a*q` and setting
`rho1=a^2*q^2/b`, the source has denominator `(-a*q^2;q)_(2*n)` and product
denominator `(a^2*q^4;q^2)_∞`.  The source's final step multiplies by
`1/(1+a*q)`.  This file records that source-order seam without asserting the
nonterminating Bailey-limit identity itself.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_5

open RNotes
open scoped BigOperators

noncomputable section

/-! ## Exact pre-final display -/

/-- Left summand before the source's final multiplication by `1/(1+a*q)`.
The homogeneous finite numerator keeps the removable `b=0` value visible.
-/
noncomputable def preFinalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * H435 a b q n * q ^ (n * (n + 1)) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-a * q ^ 2) q (2 * n))

/-- The left series in the pre-final source normalization. -/
noncomputable def preFinalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, preFinalLeftTerm a b q n

/-- Positive-index right summand in the pre-final source normalization.
`m` denotes the source index `n=m+1`, so no truncated subtraction is used.
-/
noncomputable def preFinalPositiveTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  let n := m + 1
  Upstream.finiteQPoch (a * q ^ 2) q m * H435 a b q n *
      (1 - a * q ^ (2 * n + 1)) * a ^ n *
      q ^ (n * (5 * n + 3) / 2) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (b * q ^ 2) (q ^ 2) n)

/-- The pre-final right series, with the isolated source `n=0` term shown as
the leading `1` in Bailey's braces. -/
noncomputable def preFinalRightSeries (a b q : ℂ) : ℂ :=
  qPochhammerInfinity (b * q ^ 2) (q ^ 2) /
      qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) *
    (1 + ∑' m : ℕ, preFinalPositiveTerm a b q m)

/-- The source-order proposition immediately before the final normalization.
Its proof belongs to the analytic Bailey-limit layer, not to this algebraic
bridge file.
-/
def preFinalStatement (a b q : ℂ) : Prop :=
  preFinalLeftSeries a b q = preFinalRightSeries a b q

/-! ## Prefix and product identities used in the source derivation -/

/-- `(1+a*q)` restores the printed odd left prefix. -/
theorem preFinal_left_prefix (a q : ℂ) (n : ℕ) :
    (1 + a * q) * Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) =
      Upstream.finiteQPoch (-a * q) q (2 * n + 1) := by
  have h := finiteQPoch_parameter_shift (-a * q) q (2 * n)
  have harg : (-a * q) * q = -a * q ^ 2 := by ring
  have hexp : (-a * q) * q ^ (2 * n) = -a * q ^ (2 * n + 1) := by
    rw [pow_succ']
    ring
  rw [harg, hexp] at h
  rw [Upstream.finiteQPoch_succ]
  convert h using 1 <;> (try rfl) <;> ring

/-- The global product shifts from `(a^2*q^4;q^2)_∞` to the printed
`(a^2*q^2;q^2)_∞`, exposing the two factors used by the final normalization.
-/
theorem aInfinity_preFinal_shift (a q : ℂ) (hq : ‖q‖ < 1) :
    aInfinity a q =
      (1 - a * q) * (1 + a * q) *
        qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (a ^ 2 * q ^ 2) (q ^ 2) hq2 1
  have harg : (a ^ 2 * q ^ 2) * q ^ 2 = a ^ 2 * q ^ 4 := by ring
  have hfinite :
      Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) 1 =
        1 - a ^ 2 * q ^ 2 := by
    rw [show 1 = 0 + 1 by omega, Upstream.finiteQPoch_succ]
    simp
  simp only [pow_one] at h
  rw [hfinite, harg] at h
  unfold aInfinity
  simpa only [show 1 - a ^ 2 * q ^ 2 =
      (1 - a * q) * (1 + a * q) by ring] using h

/-- For positive source index, `(1-a*q)` restores the printed prefix from
the pre-final prefix `(a*q^2;q)_m`. -/
theorem positive_right_prefix (a q : ℂ) (m : ℕ) :
    (1 - a * q) * Upstream.finiteQPoch (a * q ^ 2) q m =
      Upstream.finiteQPoch (a * q) q (m + 1) := by
  have h := finiteQPoch_parameter_shift (a * q) q m
  have harg : (a * q) * q = a * q ^ 2 := by ring
  rw [harg] at h
  rw [Upstream.finiteQPoch_succ]
  simpa only [show m + 1 = 1 + m by omega, mul_comm] using h

end

end RNotes.PartII.Chapter04.Entry_4_3_5


