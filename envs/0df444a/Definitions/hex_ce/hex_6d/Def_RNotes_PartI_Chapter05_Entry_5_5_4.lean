-- Prove2me | Definitions.hex_ce.hex_6d.Def_RNotes_PartI_Chapter05_Entry_5_5_4
-- name    : RNotes_PartI_Chapter05_Entry_5_5_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:57.604738+00:00
-- url     : https://prove2.me/theorems/ce6d0097-a988-56b1-9c81-9b881fc78228
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_5_4
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_5_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_5_4 of the rnote repository at 70aab5fc.

import Definitions.hex_65.hex_cb.Def_RNotes_PartI_Chapter05_OddPart

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.5.4 (Lost Notebook p. 27)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 142,
one-based PDF page 150.

*Entry 5.5.4.* Let `ω` be a cube root of unity and let `{a_i}` be an arbitrary
sequence.  Then
`1/(1 - ω/(a_1 - ω^2/(1 - ω/(a_2 - ω^2/(1 - ⋯)))))`
`= 1 + ω/(1 + a_1 - 1/(1 + a_2 - 1/(1 + a_3 - ⋯)))`.                (5.5.7)

Encoding.  Formal continued fractions; the right side is the odd part of the
left side.  Left side `= K(b_k/d_k)` with `b_1 = 1`, `b_{2j} = -ω`,
`b_{2j+1} = -ω^2`, `d_{2j} = a_j`, `d_{2j+1} = 1`; right side
`= 1 + K(β_k/δ_k)` with `β_1 = ω`, `β_{k+1} = -1`, `δ_k = 1 + a_k`.
`ω` is a *primitive* cube root of unity, encoded as `ω^2 + ω + 1 = 0`.

Numerical check (sympy, exact): with `ω = e^{2πi/3}` the left side with `2k+1`
terms equals the right side with `k` terms for `k = 1,2,3` (canonical
numerator/denominator ratios exactly `1`).  **Doubt:** for the trivial cube root
`ω = 1` the identity is FALSE already at `k = 1` (no truncation matches), so
"cube root of unity" must mean a primitive one.  Verdict (primitive `ω`): TRUE.
-/

namespace RNotes.PartI.Chapter05.Entry_5_5_4

open RNotes.PartI.Chapter05.ContinuedFractionDefs RNotes.PartI.Chapter05.OddPart

variable {K : Type*} [CommRing K]

/-- Partial numerators of the left side of (5.5.7). -/
def bL (ω : K) (k : ℕ) : K := if k ≤ 1 then 1 else if k % 2 = 0 then -ω else -ω ^ 2

/-- Partial denominators of the left side of (5.5.7) (`a` indexed from `1`). -/
def dL (a : ℕ → K) (k : ℕ) : K := if k % 2 = 0 then a (k / 2) else 1

/-- Partial numerators of the right side of (5.5.7) after the leading `1`. -/
def βR (ω : K) (k : ℕ) : K := if k ≤ 1 then ω else -1

/-- Partial denominators of the right side of (5.5.7). -/
def δR (a : ℕ → K) (k : ℕ) : K := 1 + a k

lemma bL_even (ω : K) (j : ℕ) : bL ω (2 * j + 2) = -ω := by
  unfold bL; rw [if_neg (by omega), if_pos (by omega)]

lemma bL_odd (ω : K) (j : ℕ) : bL ω (2 * j + 3) = -ω ^ 2 := by
  unfold bL; rw [if_neg (by omega), if_neg (by omega)]

lemma dL_even (a : ℕ → K) (j : ℕ) : dL a (2 * j + 2) = a (j + 1) := by
  unfold dL; rw [if_pos (by omega), show (2 * j + 2) / 2 = j + 1 by omega]

/-- Entry 5.5.4 (odd-part identity of canonical numerators and denominators). -/
theorem entry_5_5_4 (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (a : ℕ → K) (k : ℕ) :
    cfP (bL ω) (dL a) (2 * k + 1) = cfQ (βR ω) (δR a) k + cfP (βR ω) (δR a) k ∧
      cfQ (bL ω) (dL a) (2 * k + 1) = cfQ (βR ω) (δR a) k := by
  apply odd_part
  · simp [bL]
  · intro k; unfold dL; rw [if_neg (by omega)]
  · have h2 := bL_even ω 0
    have h3 := bL_odd ω 0
    have d2 := dL_even a 0
    norm_num at h2 h3 d2
    rw [h2, h3, d2]; simp only [δR]; linear_combination hω
  · have h2 := bL_even ω 0
    norm_num at h2
    rw [h2]; simp [βR]
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, show 2 * k + 5 = 2 * (k + 1) + 3 by ring,
      bL_even, bL_odd, dL_even]
    simp only [δR]
    linear_combination hω
  · intro k
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, bL_even, bL_odd]
    simp only [βR]
    rw [if_neg (by omega)]
    linear_combination (ω - 1) * hω

/-- Entry 5.5.4 (equality of approximant values when the right-side denominator is nonzero). -/
theorem entry_5_5_4_value {F : Type*} [Field F] (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    (a : ℕ → F) (k : ℕ) (hQ : cfQ (βR ω) (δR a) k ≠ 0) :
    1 + cfP (βR ω) (δR a) k / cfQ (βR ω) (δR a) k =
      cfP (bL ω) (dL a) (2 * k + 1) / cfQ (bL ω) (dL a) (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := entry_5_5_4 ω hω a k
  exact value_eq _ _ _ _ h1 h2 hQ

end RNotes.PartI.Chapter05.Entry_5_5_4


