-- Prove2me | Definitions.hex_af.hex_37.Def_RNotes_PartI_Chapter05_Entry_5_5_1
-- name    : RNotes_PartI_Chapter05_Entry_5_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:38.957288+00:00
-- url     : https://prove2.me/theorems/af370681-fd90-5098-be57-c0b0ab3f1811
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_5_1
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_5_1 of the rnote repository at 70aab5fc.

import Definitions.hex_65.hex_cb.Def_RNotes_PartI_Chapter05_OddPart

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.5.1 (Lost Notebook p. 54)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 140,
one-based PDF page 148.

*Entry 5.5.1.* For each positive integer `n`,
`1 + aq/(1 + a^2q^4/(1 + a^2q^8/(1 + a^2q^12/(1 + ⋯ + a^2q^{4(n-1)}/1))))`
`= 1/(1 - aq/(1 + aq/(1 - aq^3/(1 + aq^3/(1 - ⋯ - aq^{2n-1}/(1 + aq^{2n-1}/1))))))`,
where for `n = 1` the left side is understood to equal `1 + aq`.     (5.5.1)

Encoding (canonical numerators/denominators, `ContinuedFractionDefs`):
* left side `= 1 + K(β_k/1)`, `k = 1..n`, with `β_1 = aq`, `β_{k+1} = a^2 q^{4k}`;
* right side `= K(b_k/1)`, `k = 1..2n+1`, with `b_1 = 1`,
  `b_{2j} = -a q^{2j-1}`, `b_{2j+1} = a q^{2j-1}`.
`entry_5_5_1` is the identity of the two finite continued fractions as rational
functions: the right side's canonical numerator/denominator are exactly
`(Q + P, Q)` of the left side, for all values of `a, q` in any commutative
ring.  `entry_5_5_1_value` is the equality of values whenever the left-side
denominator is nonzero.

Numerical check (sympy, exact rational functions): `n = 1,…,5`, difference `0`;
canonical numerator/denominator ratios exactly `1` for `n = 0,…,3`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter05.Entry_5_5_1

open RNotes.PartI.Chapter05.ContinuedFractionDefs RNotes.PartI.Chapter05.OddPart

variable {K : Type*} [CommRing K]

/-- Partial numerators of the right side of (5.5.1). -/
def bR (a q : K) (k : ℕ) : K :=
  if k ≤ 1 then 1 else if k % 2 = 0 then -(a * q ^ (k - 1)) else a * q ^ (k - 2)

/-- Partial numerators of the left side of (5.5.1) (after the leading `1`). -/
def βL (a q : K) (k : ℕ) : K :=
  if k ≤ 1 then a * q else a ^ 2 * q ^ (4 * (k - 1))

lemma bR_even (a q : K) (j : ℕ) : bR a q (2 * j + 2) = -(a * q ^ (2 * j + 1)) := by
  unfold bR
  rw [if_neg (by omega), if_pos (by omega), show 2 * j + 2 - 1 = 2 * j + 1 by omega]

lemma bR_odd (a q : K) (j : ℕ) : bR a q (2 * j + 3) = a * q ^ (2 * j + 1) := by
  unfold bR
  rw [if_neg (by omega), if_neg (by omega), show 2 * j + 3 - 2 = 2 * j + 1 by omega]

lemma βL_succ_succ (a q : K) (k : ℕ) : βL a q (k + 2) = a ^ 2 * q ^ (4 * (k + 1)) := by
  unfold βL
  rw [if_neg (by omega), show k + 2 - 1 = k + 1 by omega]

/-- Entry 5.5.1 (identity of canonical numerators and denominators). -/
theorem entry_5_5_1 (a q : K) (n : ℕ) (_hn : 0 < n) :
    cfP (bR a q) (fun _ => 1) (2 * n + 1) =
        cfQ (βL a q) (fun _ => 1) n + cfP (βL a q) (fun _ => 1) n ∧
      cfQ (bR a q) (fun _ => 1) (2 * n + 1) = cfQ (βL a q) (fun _ => 1) n := by
  apply odd_part
  · simp [bR]
  · intro k; rfl
  · have h2 := bR_even a q 0
    have h3 := bR_odd a q 0
    norm_num at h2 h3
    rw [h2, h3]; ring
  · have h2 := bR_even a q 0
    norm_num at h2
    rw [h2]; simp [βL]
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, show 2 * k + 5 = 2 * (k + 1) + 3 by ring,
      bR_even, bR_odd]
    ring
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, show 2 * k + 3 = 2 * k + 3 by ring,
      bR_even, bR_odd, βL_succ_succ,
      show 4 * (k + 1) = (2 * k + 1) + (2 * (k + 1) + 1) by ring, pow_add]
    ring

/-- Entry 5.5.1 (equality of values, left-side denominator nonzero). -/
theorem entry_5_5_1_value {F : Type*} [Field F] (a q : F) (n : ℕ) (hn : 0 < n)
    (hQ : cfQ (βL a q) (fun _ => 1) n ≠ 0) :
    1 + cfP (βL a q) (fun _ => 1) n / cfQ (βL a q) (fun _ => 1) n =
      cfP (bR a q) (fun _ => 1) (2 * n + 1) / cfQ (bR a q) (fun _ => 1) (2 * n + 1) := by
  obtain ⟨h1, h2⟩ := entry_5_5_1 a q n hn
  exact value_eq _ _ _ _ h1 h2 hQ

end RNotes.PartI.Chapter05.Entry_5_5_1


