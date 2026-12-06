-- Prove2me | Definitions.hex_3e.hex_89.Def_RNotes_PartI_Chapter05_Entry_5_5_2
-- name    : RNotes_PartI_Chapter05_Entry_5_5_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:33.182061+00:00
-- url     : https://prove2.me/theorems/3e8970fc-78d8-568b-9d47-ab67ba374fbc
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_5_2
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_5_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_5_2 of the rnote repository at 70aab5fc.

import Definitions.hex_65.hex_cb.Def_RNotes_PartI_Chapter05_OddPart

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.5.2 (Lost Notebook p. 27)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 142,
one-based PDF page 150.

*Entry 5.5.2.* Let `{a_i}` be an arbitrary sequence.  Then
`1/(1 - a_1/(1 + a_1/(1 - a_2/(1 + a_2/(1 - ⋯)))))`
`= 1 + a_1/(1 + a_1a_2/(1 + a_2a_3/(1 + ⋯)))`.                    (5.5.5)

Encoding.  For an arbitrary sequence the equality is one of formal continued
fractions: the right side is the odd part of the left side (book's proof via
Theorem 5.5.1).  Left side `= K(b_k/1)` with `b_1 = 1`, `b_{2j} = -a_j`,
`b_{2j+1} = a_j`; right side `= 1 + K(β_k/1)` with `β_1 = a_1`,
`β_{k+1} = a_k a_{k+1}`.  The theorem: for every `k`, the canonical
numerator/denominator of the `(2k+1)`th approximant of the left side equal
`(Q_k + P_k, Q_k)` of the `k`th approximant of the right side (so the
approximants agree as rational functions; value form when `Q_k ≠ 0`).

Numerical check (sympy, exact rational functions in `a_1,…,a_5`): left side with
`2k+1` partial numerators equals right side with `k` for `k = 1,…,4`;
canonical numerator/denominator ratios exactly `1`.  Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter05.Entry_5_5_2

open RNotes.PartI.Chapter05.ContinuedFractionDefs RNotes.PartI.Chapter05.OddPart

variable {K : Type*} [CommRing K]

/-- Partial numerators of the left side of (5.5.5) (`a` indexed from `1`). -/
def bL (a : ℕ → K) (k : ℕ) : K :=
  if k ≤ 1 then 1 else if k % 2 = 0 then -a (k / 2) else a (k / 2)

/-- Partial numerators of the right side of (5.5.5) after the leading `1`. -/
def βR (a : ℕ → K) (k : ℕ) : K :=
  if k ≤ 1 then a 1 else a (k - 1) * a k

lemma bL_even (a : ℕ → K) (j : ℕ) : bL a (2 * j + 2) = -a (j + 1) := by
  unfold bL
  rw [if_neg (by omega), if_pos (by omega), show (2 * j + 2) / 2 = j + 1 by omega]

lemma bL_odd (a : ℕ → K) (j : ℕ) : bL a (2 * j + 3) = a (j + 1) := by
  unfold bL
  rw [if_neg (by omega), if_neg (by omega), show (2 * j + 3) / 2 = j + 1 by omega]

/-- Entry 5.5.2 (odd-part identity of canonical numerators and denominators). -/
theorem entry_5_5_2 (a : ℕ → K) (k : ℕ) :
    cfP (bL a) (fun _ => 1) (2 * k + 1) =
        cfQ (βR a) (fun _ => 1) k + cfP (βR a) (fun _ => 1) k ∧
      cfQ (bL a) (fun _ => 1) (2 * k + 1) = cfQ (βR a) (fun _ => 1) k := by
  apply odd_part
  · simp [bL]
  · intro k; rfl
  · have h2 := bL_even a 0
    have h3 := bL_odd a 0
    norm_num at h2 h3
    rw [h2, h3]; ring
  · have h2 := bL_even a 0
    norm_num at h2
    rw [h2]; simp [βR]
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, show 2 * k + 5 = 2 * (k + 1) + 3 by ring,
      bL_even, bL_odd]
    ring
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, bL_even, bL_odd]
    unfold βR
    rw [if_neg (by omega), show k + 2 - 1 = k + 1 by omega]
    ring

/-- Entry 5.5.2 (equality of approximant values when the right-side denominator is nonzero). -/
theorem entry_5_5_2_value {F : Type*} [Field F] (a : ℕ → F) (k : ℕ)
    (hQ : cfQ (βR a) (fun _ => 1) k ≠ 0) :
    1 + cfP (βR a) (fun _ => 1) k / cfQ (βR a) (fun _ => 1) k =
      cfP (bL a) (fun _ => 1) (2 * k + 1) / cfQ (bL a) (fun _ => 1) (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := entry_5_5_2 a k
  exact value_eq _ _ _ _ h1 h2 hQ

end RNotes.PartI.Chapter05.Entry_5_5_2


