-- Prove2me | Definitions.hex_1e.hex_33.Def_RNotes_PartI_Chapter02_Entry_2_2_4
-- name    : RNotes_PartI_Chapter02_Entry_2_2_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:05:08.912553+00:00
-- url     : https://prove2.me/theorems/1e330cea-9470-5860-b854-4cfb39c9e09a
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_2_4
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_2_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_2_4 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_11.hex_7c.Def_RNotes_PartI_Chapter02_SignedCMPairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.2.4

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 63
(one-based PDF page 73); lost notebook p. 210.
Candidate: `AB-LN-P1-C02-ENTRY-02.02.04-P01`.

Verbatim (rendered page read by eye):

    Entry 2.2.4. We have
      S(e^{-π/√15}) = ((5√5 - 3 + √(30(5 - √5)))/4)^{1/5}.   (2.2.26)

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 800, 2026-12-03): `S(q) - RHS = 0`
(both 1.34007239030614...).  The statement was transcribed as `S(e^{-π√15}) = (√5-1)/2 (3-√5)^{1/5}`
until 2026-12-03, which is false (S = 0.0877 there); see ERRATA.md, P1-2.2.4/2.2.5.

The statement asserts that the continued fraction *converges* to the printed
value, which is the source meaning of `S(q) = value`; the equation for the
limit value `S` follows (`entry_2_2_4_value`).

Proof: Conditional on the modular equation M35At at the CM point cmBase 3.
-/

namespace RNotes.PartI.Chapter02.Entry_2_2_4

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.SignedCMPairs

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi / Real.sqrt 15)

/-- The printed value. -/
noncomputable def value : ℝ :=
  ((5 * Real.sqrt 5 - 3 + Real.sqrt (30 * (5 - Real.sqrt 5))) / 4) ^ ((1 : ℝ) / 5)


open RNotes.PartI.Chapter02.AlgebraicReciprocity (q K)

private theorem q24 : q (cmBase 3)=q₀ := by
  unfold q cmBase q₀
  norm_num <;> congr 1 <;> ring

/-- Local endpoint reduction: avoids importing SignedCMPairsEndpoints,
which itself imports this module. -/
private theorem value_from_M35 (hM : M35At (cmBase 3)) : S q₀ = value := by
  have ha := (cmBase_data 3 (by norm_num)).1
  have hk := (K_pair15 hM).1
  let u := (5*Real.sqrt (5:ℝ)-3)/4
  let D := Real.sqrt (30*(5-Real.sqrt (5:ℝ)))/4
  have hK : K (cmBase 3)=11-2*u := by
    dsimp [u]
    linarith only [hk]
  have hrad : 0 ≤ 30*(5-Real.sqrt (5:ℝ)) := by
    linarith [sqrt5_bounds.2]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD2 : D^2=u^2+1 := by
    dsimp [D,u]
    rw [div_pow,Real.sq_sqrt hrad]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h := S_radical_of_K (cmBase 3) u D ha hK hD hD2
  rw [q24] at h
  unfold value
  simpa only [u,D,← add_div] using h

/-- Entry 2.2.4: the approximants of `S(q₀)` converge to the printed value.
    Conditional on the modular equation M35At at the CM point cmBase 3. -/
theorem entry_2_2_4_of_M35 (hM : M35At (cmBase 3)) :
    Tendsto (srApprox q₀) atTop (nhds value) := by
  have ha := (cmBase_data 3 (by norm_num)).1
  have ht := (RRRealConvergence.srApprox_tendsto_S
    (q (cmBase 3)) (nome_pos _) (nome_lt_one _ ha)).1
  rw [q24, value_from_M35 hM] at ht
  exact ht

/-- Entry 2.2.4 for the limit value `S(q₀)`.
    Conditional on the modular equation M35At at the CM point cmBase 3. -/
theorem entry_2_2_4_value_of_M35 (hM : M35At (cmBase 3)) :
    S q₀ = value :=
  value_from_M35 hM

/-- Open: the modular input `M35At (cmBase 3)` for this entry. It was declared as an `axiom` (after its use, so
the module did not compile) until 2026-12-03; it is now an ordinary unproved theorem. -/
theorem M35At_axiom : M35At (cmBase 3) := by
  exact M35At_cmBase3

/-- Entry 2.2.4: the approximants of `S(q₀)` converge to the printed value.
    Uses the open theorem M35At_axiom for the modular equation. -/
theorem entry_2_2_4 : Tendsto (srApprox q₀) atTop (nhds value) :=
  entry_2_2_4_of_M35 M35At_axiom

/-- Entry 2.2.4 for the limit value `S(q₀)`.
    Uses the open theorem M35At_axiom for the modular equation. -/
theorem entry_2_2_4_value : S q₀ = value :=
  S_eq_of_tendsto entry_2_2_4


end RNotes.PartI.Chapter02.Entry_2_2_4


