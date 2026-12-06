-- Prove2me | Definitions.hex_5d.hex_59.Def_RNotes_PartI_Chapter05_Entry_5_5_3
-- name    : RNotes_PartI_Chapter05_Entry_5_5_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:34.035548+00:00
-- url     : https://prove2.me/theorems/5d59b96e-1690-5120-a102-941440b323ff
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_5_3
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_5_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_5_3 of the rnote repository at 70aab5fc.

import Definitions.hex_65.hex_cb.Def_RNotes_PartI_Chapter05_OddPart

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.5.3 (Lost Notebook p. 27)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 142,
one-based PDF page 150.

*Entry 5.5.3.* Let `{a_i}` be an arbitrary sequence.  Then
`1/(1 - 1/(a_1 + 1/(1 - 1/(a_2 + 1/(1 - 1/(a_3 - ⋯))))))`
`= 1 + 1/(a_1 + 1/(a_2 + 1/(a_3 + ⋯)))`.                           (5.5.6)

Encoding.  Formal continued fractions; the right side is the odd part of the
left side.  Left side `= K(b_k/d_k)` with `b_1 = 1`, `b_{2j} = -1`,
`b_{2j+1} = 1`, `d_{2j} = a_j`, `d_{2j+1} = 1`; right side `= 1 + K(1/a_k)`.
For every `k` the canonical numerator/denominator of the `(2k+1)`th approximant
of the left side equal `(Q_k + P_k, Q_k)` of the `k`th approximant of the right
side.

Numerical check (sympy, exact rational functions in `a_1,…,a_5`): left side with
`2k+1` terms equals right side with `k` terms, `k = 1,…,4`; canonical
numerator/denominator ratios exactly `1`.  Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter05.Entry_5_5_3

open RNotes.PartI.Chapter05.ContinuedFractionDefs RNotes.PartI.Chapter05.OddPart

variable {K : Type*} [CommRing K]

/-- Partial numerators of the left side of (5.5.6). -/
def bL (k : ℕ) : K := if k ≤ 1 then 1 else if k % 2 = 0 then -1 else 1

/-- Partial denominators of the left side of (5.5.6) (`a` indexed from `1`). -/
def dL (a : ℕ → K) (k : ℕ) : K := if k % 2 = 0 then a (k / 2) else 1

lemma bL_even (j : ℕ) : (bL (2 * j + 2) : K) = -1 := by
  unfold bL; rw [if_neg (by omega), if_pos (by omega)]

lemma bL_odd (j : ℕ) : (bL (2 * j + 3) : K) = 1 := by
  unfold bL; rw [if_neg (by omega), if_neg (by omega)]

lemma dL_even (a : ℕ → K) (j : ℕ) : dL a (2 * j + 2) = a (j + 1) := by
  unfold dL; rw [if_pos (by omega), show (2 * j + 2) / 2 = j + 1 by omega]

/-- Entry 5.5.3 (odd-part identity of canonical numerators and denominators). -/
theorem entry_5_5_3 (a : ℕ → K) (k : ℕ) :
    cfP bL (dL a) (2 * k + 1) = cfQ (fun _ => 1) a k + cfP (fun _ => 1) a k ∧
      cfQ bL (dL a) (2 * k + 1) = cfQ (fun _ => 1) a k := by
  apply odd_part
  · simp [bL]
  · intro k; unfold dL; rw [if_neg (by omega)]
  · have h2 := bL_even (K := K) 0
    have h3 := bL_odd (K := K) 0
    have d2 := dL_even a 0
    norm_num at h2 h3 d2
    rw [h2, h3, d2]; ring
  · have h2 := bL_even (K := K) 0
    norm_num at h2
    rw [h2]; ring
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, show 2 * k + 5 = 2 * (k + 1) + 3 by ring,
      bL_even, bL_odd, dL_even]
    ring
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, bL_even, bL_odd]
    ring

/-- Entry 5.5.3 (equality of approximant values when the right-side denominator is nonzero). -/
theorem entry_5_5_3_value {F : Type*} [Field F] (a : ℕ → F) (k : ℕ)
    (hQ : cfQ (fun _ => 1) a k ≠ 0) :
    1 + cfP (fun _ => 1) a k / cfQ (fun _ => 1) a k =
      cfP bL (dL a) (2 * k + 1) / cfQ bL (dL a) (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := entry_5_5_3 a k
  exact value_eq _ _ _ _ h1 h2 hQ

end RNotes.PartI.Chapter05.Entry_5_5_3


