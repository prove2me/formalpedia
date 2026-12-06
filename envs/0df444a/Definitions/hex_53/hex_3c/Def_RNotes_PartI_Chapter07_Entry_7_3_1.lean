-- Prove2me | Definitions.hex_53.hex_3c.Def_RNotes_PartI_Chapter07_Entry_7_3_1
-- name    : RNotes_PartI_Chapter07_Entry_7_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:10.547313+00:00
-- url     : https://prove2.me/theorems/533c8d67-d8f9-5a3e-a331-4d451dcd842c
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_3_1 of the rnote repository at 70aab5fc.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 7.3.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed
pages 188--189 (one-based PDF pages 195--196), equations (7.3.7)--(7.3.9).
Candidates: `AB-LN-P1-C07-ENTRY-07.03.01-P01` and
`AB-LN-P1-C07-ENTRY-07.03.01-P02`.
-/

namespace RNotes.PartI.Chapter07.Entry_7_3_1

open Filter Asymptotics

/-! The finite continued fraction is evaluated from its last denominator
backwards.  This keeps the source's minus signs literal and makes the limit
independent of an informal ellipsis. -/

/-- The depth-`n` tail beginning with denominator number `k`. -/
noncomputable def tail (x : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, k + 1 => 1 + Real.exp ((k + 1 : ℕ) * x)
  | n + 1, k => tail x 0 k - 1 / tail x n (k + 1)

/-- The source continued fraction, defined as the limit of its finite
approximants rather than by Lean's totalized infinite syntax. -/
noncomputable def continuedFraction (x : ℝ) : ℝ :=
  limUnder atTop (fun n => 1 / tail x n 0)

/-- The coefficient formula printed immediately after (7.3.7). -/
noncomputable def zetaAt (s : ℕ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else 1 / (n : ℝ) ^ s

/-- The real Dirichlet series for the quadratic character modulo three. -/
noncomputable def characterLAt (s : ℕ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (jacobiSym (n : ℤ) 3 : ℝ) / (n : ℝ) ^ s

noncomputable def coefficient (nu : ℕ) : ℝ :=
  4 * Real.Gamma nu * zetaAt nu * characterLAt (nu + 1) /
    (2 * Real.pi / Real.sqrt 3) ^ (2 * nu + 1)

/-- Source meaning of `G(x) ~ a₂x²+a₄x⁴+⋯`: every finite even
prefix has a remainder smaller than its last retained scale. -/
noncomputable def HasEvenExpansion (G : ℝ → ℝ) : Prop :=
  ∀ N : ℕ,
    (fun x => G x - ∑ n ∈ Finset.range (N + 1), coefficient (2 * n + 2) * x ^ (2 * n + 2))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ (2 * N + 2))

/-- `AB-LN-P1-C07-ENTRY-07.03.01-P01`: equation (7.3.7), together with
the three coefficient values in (7.3.8).  The displayed expansion for `G`
continues with an ellipsis, so this statement records exactly its printed
coefficient law and the explicit values rather than guessing a remainder. -/
noncomputable def part01LiteralStatement : Prop :=
  ∃ G : ℝ → ℝ, HasEvenExpansion G ∧
    (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0),
      Real.rpow (3 * x) (1 / 3 : ℝ) * continuedFraction x =
        Real.Gamma (1 / 3 : ℝ) / Real.Gamma (2 / 3 : ℝ) * Real.exp (G x)) ∧
    coefficient 2 = 1 / 108 ∧ coefficient 4 = 1 / 4320 ∧ coefficient 6 = 1 / 38880

/-- The source explicitly leaves the full meaning and remainder scale of
`G(x) ∼ a₂x²+a₄x⁴+⋯` unstated. -/
def sourceOmission : String :=
  "The source prints an asymptotic-series ellipsis; HasEvenExpansion records its standard Poincare meaning."

/-- `AB-LN-P1-C07-ENTRY-07.03.01-P02`: equation (7.3.9), with the
source's continuously varying coefficient index represented by `nu`. -/
def part02TranscriptionStatus : String :=
  "pending: the phrase 'minimum value of a_nu*x^nu' treats nu continuously in the proof and needs a source-audited Lean domain"

end RNotes.PartI.Chapter07.Entry_7_3_1


