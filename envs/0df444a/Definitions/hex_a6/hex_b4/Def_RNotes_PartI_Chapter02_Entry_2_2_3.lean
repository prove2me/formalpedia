-- Prove2me | Definitions.hex_a6.hex_b4.Def_RNotes_PartI_Chapter02_Entry_2_2_3
-- name    : RNotes_PartI_Chapter02_Entry_2_2_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:05:08.270821+00:00
-- url     : https://prove2.me/theorems/a6b47b18-b460-52d2-a5f5-c181b353cbb7
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_2_3
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_2_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_2_3 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_11.hex_7c.Def_RNotes_PartI_Chapter02_SignedCMPairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.2.3

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 63
(one-based PDF page 73); lost notebook p. 210.
Candidate: `AB-LN-P1-C02-ENTRY-02.02.03-P01`.

Verbatim (rendered page read by eye):

    Entry 2.2.3. We have
      S(e^{-π√(7/5)}) = (-5√5 - 7 + √(35(5 + 2√5)))^{1/5}.   (2.2.25)

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q) - RHS = 4.0e-40`.  Verdict: TRUE.

The statement asserts that the continued fraction *converges* to the printed
value, which is the source meaning of `S(q) = value`; the equation for the
limit value `S` follows (`entry_2_2_3_value`).

Proof: Conditional on the modular equation M57At at the CM point cmBase 7.
-/

namespace RNotes.PartI.Chapter02.Entry_2_2_3

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.SignedCMPairs

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi * Real.sqrt (7 / 5))

/-- The printed value. -/
noncomputable def value : ℝ :=
  (-5 * Real.sqrt 5 - 7 + Real.sqrt (35 * (5 + 2 * Real.sqrt 5))) ^ ((1 : ℝ) / 5)

open RNotes.PartI.Chapter02.AlgebraicReciprocity (q K)

private theorem q23 : q (7 * cmBase 7) = q₀ := by
  unfold q q₀
  rw [(cmBase_data 7 (by norm_num)).2.2]

private theorem value_from_M57 (hM : M57At (cmBase 7)) : S q₀ = value := by
  have ha := (cmBase_data 7 (by norm_num)).1
  have hb : 0 < 7 * cmBase 7 := mul_pos (by norm_num) ha
  have hk := (K_pair35 hM).2
  let u : ℝ := -5 * Real.sqrt 5 - 7
  let D : ℝ := Real.sqrt (35 * (5 + 2 * Real.sqrt 5))
  have hK : K (7 * cmBase 7) = 11 - 2 * u := by
    dsimp only [u]
    linarith only [hk]
  have hrad : 0 ≤ 35 * (5 + 2 * Real.sqrt (5 : ℝ)) := by
    positivity
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = u ^ 2 + 1 := by
    dsimp only [D, u]
    rw [Real.sq_sqrt hrad]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h := S_radical_of_K (7 * cmBase 7) u D hb hK hD hD2
  rw [q23] at h
  exact h

/-- Entry 2.2.3: the approximants of `S(q₀)` converge to the printed value.
    Conditional on the modular equation M57At at the CM point cmBase 7. -/
theorem entry_2_2_3_of_M57 (hM : M57At (cmBase 7)) :
    Tendsto (srApprox q₀) atTop (nhds value) := by
  have ha := (cmBase_data 7 (by norm_num)).1
  have hb : 0 < 7 * cmBase 7 := mul_pos (by norm_num) ha
  have ht := (RRRealConvergence.srApprox_tendsto_S
    (q (7 * cmBase 7)) (nome_pos _) (nome_lt_one _ hb)).1
  rw [q23, value_from_M57 hM] at ht
  exact ht

/-- Entry 2.2.3 for the limit value `S(q₀)`.
    Conditional on the modular equation M57At at the CM point cmBase 7. -/
theorem entry_2_2_3_value_of_M57 (hM : M57At (cmBase 7)) :
    S q₀ = value :=
  value_from_M57 hM

/-- Open: the modular input `M57At (cmBase 7)` for this entry. It was declared as an `axiom` (after its use, so
the module did not compile) until 2026-12-03; it is now an ordinary unproved theorem. -/
theorem M57At_axiom : M57At (cmBase 7) := by
  exact M57At_cmBase7

/-- Entry 2.2.3: the approximants of `S(q₀)` converge to the printed value.
    Uses the open theorem M57At_axiom for the modular equation. -/
theorem entry_2_2_3 : Tendsto (srApprox q₀) atTop (nhds value) :=
  entry_2_2_3_of_M57 M57At_axiom

/-- Entry 2.2.3 for the limit value `S(q₀)`.
    Uses the open theorem M57At_axiom for the modular equation. -/
theorem entry_2_2_3_value : S q₀ = value :=
  S_eq_of_tendsto entry_2_2_3


end RNotes.PartI.Chapter02.Entry_2_2_3


