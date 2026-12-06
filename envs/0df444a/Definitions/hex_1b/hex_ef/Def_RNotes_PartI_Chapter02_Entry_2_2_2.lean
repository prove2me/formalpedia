-- Prove2me | Definitions.hex_1b.hex_ef.Def_RNotes_PartI_Chapter02_Entry_2_2_2
-- name    : RNotes_PartI_Chapter02_Entry_2_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:04:03.140151+00:00
-- url     : https://prove2.me/theorems/1befc842-c879-52ff-8a1a-c29afde26719
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_2_2 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_11.hex_7c.Def_RNotes_PartI_Chapter02_SignedCMPairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.2.2

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 62
(one-based PDF page 72); lost notebook pp. 204, 210.
Candidate: `AB-LN-P1-C02-ENTRY-02.02.02-P01`.

Verbatim (rendered page read by eye):

    Entry 2.2.2. We have
      S(e^{-π/√35}) = (5√5 - 7 + √(35(5 - 2√5)))^{1/5}.

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q) - RHS = 0 (below 1e-40)`.  Verdict: TRUE.

The statement asserts that the continued fraction *converges* to the printed
value, which is the source meaning of `S(q) = value`; the equation for the
limit value `S` follows (`entry_2_2_2_value`).

Proof: Conditional on the modular equation M57At at the CM point cmBase 7.
-/

namespace RNotes.PartI.Chapter02.Entry_2_2_2

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.SignedCMPairs

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi / Real.sqrt 35)

/-- The printed value. -/
noncomputable def value : ℝ :=
  (5 * Real.sqrt 5 - 7 + Real.sqrt (35 * (5 - 2 * Real.sqrt 5))) ^ ((1 : ℝ) / 5)


open RNotes.PartI.Chapter02.AlgebraicReciprocity (q K)

private theorem q22 : q (cmBase 7)=q₀ := by
  unfold q cmBase q₀
  norm_num <;> congr 1 <;> ring

private theorem value_from_M57 (hM : M57At (cmBase 7)) : S q₀=value := by
  have ha := (cmBase_data 7 (by norm_num)).1
  have hk := (K_pair35 hM).1
  let u := 5*Real.sqrt (5:ℝ)-7
  let D := Real.sqrt (35*(5-2*Real.sqrt (5:ℝ)))
  have hK : K (cmBase 7)=11-2*u := by
    dsimp [u]
    linarith only [hk]
  have hrad : 0 ≤ 35*(5-2*Real.sqrt (5:ℝ)) := by
    linarith [sqrt5_bounds.2]
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D^2=u^2+1 := by
    dsimp [D,u]
    rw [Real.sq_sqrt hrad]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h := S_radical_of_K (cmBase 7) u D ha hK hD hD2
  rw [q22] at h
  exact h

/-- Entry 2.2.2: the approximants of `S(q₀)` converge to the printed value.
    Conditional on the modular equation M57At at the CM point cmBase 7. -/
theorem entry_2_2_2_of_M57 (hM : M57At (cmBase 7)) :
    Tendsto (srApprox q₀) atTop (nhds value) := by
  have ha := (cmBase_data 7 (by norm_num)).1
  have ht := (RRRealConvergence.srApprox_tendsto_S
    (q (cmBase 7)) (nome_pos _) (nome_lt_one _ ha)).1
  rw [q22,value_from_M57 hM] at ht
  exact ht

/-- Entry 2.2.2 for the limit value `S(q₀)`.
    Conditional on the modular equation M57At at the CM point cmBase 7. -/
theorem entry_2_2_2_value_of_M57 (hM : M57At (cmBase 7)) :
    S q₀ = value :=
  value_from_M57 hM

/-- Open: the modular input `M57At (cmBase 7)` for this entry. It was declared as an `axiom` (after its use, so
the module did not compile) until 2026-12-03; it is now an ordinary unproved theorem. -/
theorem M57At_axiom : M57At (cmBase 7) := by
  exact M57At_cmBase7

/-- Entry 2.2.2: the approximants of `S(q₀)` converge to the printed value.
    Uses the open theorem M57At_axiom for the modular equation. -/
theorem entry_2_2_2 : Tendsto (srApprox q₀) atTop (nhds value) :=
  entry_2_2_2_of_M57 M57At_axiom

/-- Entry 2.2.2 for the limit value `S(q₀)`.
    Uses the open theorem M57At_axiom for the modular equation. -/
theorem entry_2_2_2_value : S q₀ = value :=
  S_eq_of_tendsto entry_2_2_2


end RNotes.PartI.Chapter02.Entry_2_2_2


