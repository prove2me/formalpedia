-- Prove2me | Definitions.hex_31.hex_14.Def_RNotes_PartI_Chapter02_Entry_2_4_1
-- name    : RNotes_PartI_Chapter02_Entry_2_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:45:23.390819+00:00
-- url     : https://prove2.me/theorems/31143f0b-6126-5ca6-9273-4029201e274c
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_4_1 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_0f.hex_47.Def_RNotes_PartI_Chapter02_CM24Core

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.4.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 72
(one-based PDF page 82).
Candidate: `AB-LN-P1-C02-ENTRY-02.04.01-P01`.

Verbatim (rendered page read by eye):

    Entry 2.4.1 (p. 210). We have
      S^5(e^{-π/√5}) = √(((5√5 - 11)/2)^2 + 1) - (5√5 - 11)/2.

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q)^5 - RHS = 3.4e-41`.  Verdict: TRUE.

The statement asserts that the continued fraction converges and that the fifth
power of its value is the printed number; the equation for `S` follows
(`entry_2_4_1_value`).

Proof: Via CM24Core.entry_self5, using K(1/sqrt(5)) = 5*sqrt(5) and the signed
RR fifth-power identity.
-/

namespace RNotes.PartI.Chapter02.Entry_2_4_1

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.CM24Core

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi / Real.sqrt 5)

/-- The printed value of `S^5`. -/
noncomputable def value : ℝ :=
  Real.sqrt (((5 * Real.sqrt 5 - 11) / 2) ^ 2 + 1) - (5 * Real.sqrt 5 - 11) / 2

/-- Entry 2.4.1: the approximants of `S(q₀)` converge, and the fifth power of the
limit is the printed value. -/
theorem entry_2_4_1 : ∃ s : ℝ, Tendsto (srApprox q₀) atTop (nhds s) ∧ s ^ 5 = value := by
  simpa only [q₀, value, CM24Core.radical] using CM24Core.entry_self5

/-- Entry 2.4.1 for the limit value `S(q₀)`. -/
theorem entry_2_4_1_value : S q₀ ^ 5 = value := by
  obtain ⟨s, hs, h5⟩ := entry_2_4_1
  rw [S_eq_of_tendsto hs, h5]

end RNotes.PartI.Chapter02.Entry_2_4_1


