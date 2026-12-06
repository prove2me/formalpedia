-- Prove2me | Definitions.hex_be.hex_b2.Def_RNotes_PartI_Chapter07_Entry_7_3_2
-- name    : RNotes_PartI_Chapter07_Entry_7_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:54.945552+00:00
-- url     : https://prove2.me/theorems/beb20898-a84c-597b-b872-8078c2efaeb4
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_3_2
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_3_2 of the rnote repository at 70aab5fc.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 7.3.2

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed
pages 189--190 (one-based PDF pages 196--197), equations (7.3.11)--(7.3.13).
Candidates: `AB-LN-P1-C07-ENTRY-07.03.02-P01` and
`AB-LN-P1-C07-ENTRY-07.03.02-P02`.
-/

namespace RNotes.PartI.Chapter07.Entry_7_3_2

open Filter Asymptotics

/-- The denominators `2 cosh(n*x)` in Ramanujan's second continued
fraction, evaluated backwards from a finite truncation. -/
noncomputable def tail (x : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, k + 1 => Real.exp ((k + 1 : ℕ) * x) + Real.exp (-(k + 1 : ℕ) * x)
  | n + 1, k => tail x 0 k - 1 / tail x n (k + 1)

/-- Limit of the finite approximants of (7.3.11). -/
noncomputable def continuedFraction (x : ℝ) : ℝ :=
  limUnder atTop (fun n => 1 / tail x n 0)

/-- The coefficient formula following (7.3.11), for the primitive odd
character modulo four. -/
noncomputable def zetaAt (s : ℕ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else 1 / (n : ℝ) ^ s

/-- The primitive odd character modulo four: zero on even integers, `1` in
the class `1 mod 4`, and `-1` in the class `3 mod 4`. -/
def chi4 (n : ℕ) : ℝ :=
  if Even n then 0 else if n % 4 = 1 then 1 else -1

noncomputable def coefficient (nu : ℕ) : ℝ :=
  4 * Real.Gamma nu * zetaAt nu *
      (∑' n : ℕ, if n = 0 then 0 else chi4 n / (n : ℝ) ^ (nu + 1)) /
    Real.pi ^ (2 * nu + 1)

/-- Standard Poincare meaning of the printed even asymptotic series. -/
noncomputable def HasEvenExpansion (G : ℝ → ℝ) : Prop :=
  ∀ N : ℕ,
    (fun x => G x - ∑ n ∈ Finset.range (N + 1), coefficient (2 * n + 2) * x ^ (2 * n + 2))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ (2 * N + 2))

/-- `AB-LN-P1-C07-ENTRY-07.03.02-P01`: equation (7.3.11) and the
three explicit values (7.3.12). -/
noncomputable def part01LiteralStatement : Prop :=
  ∃ G : ℝ → ℝ, HasEvenExpansion G ∧
    (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0),
      2 * Real.sqrt x * continuedFraction x =
        Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ) * Real.exp (G x)) ∧
    coefficient 2 = 1 / 48 ∧ coefficient 4 = 1 / 1152 ∧
      coefficient 6 = 61 / 362880

/-- The book again prints an ellipsis without a remainder convention. -/
def sourceOmission : String :=
  "The source prints an asymptotic-series ellipsis; HasEvenExpansion records its standard Poincare meaning."

/-- `AB-LN-P1-C07-ENTRY-07.03.02-P02`: equation (7.3.13). -/
def part02TranscriptionStatus : String :=
  "pending: the phrase 'minimum value of a_nu*x^nu' treats nu continuously in the proof and needs a source-audited Lean domain"

end RNotes.PartI.Chapter07.Entry_7_3_2


