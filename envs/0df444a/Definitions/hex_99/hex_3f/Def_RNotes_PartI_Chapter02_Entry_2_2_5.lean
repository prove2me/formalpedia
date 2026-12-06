-- Prove2me | Definitions.hex_99.hex_3f.Def_RNotes_PartI_Chapter02_Entry_2_2_5
-- name    : RNotes_PartI_Chapter02_Entry_2_2_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:05:19.017647+00:00
-- url     : https://prove2.me/theorems/993f6a18-aa8a-54a3-94cd-58aab0ad1f64
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_2_5
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_2_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_2_5 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_11.hex_7c.Def_RNotes_PartI_Chapter02_SignedCMPairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.2.5

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 63
(one-based PDF page 73); lost notebook p. 210.
Candidate: `AB-LN-P1-C02-ENTRY-02.02.05-P01`.

Verbatim (rendered page read by eye):

    Entry 2.2.5. We have
      S(e^{-π√(3/5)}) = ((-5√5 - 3 + √(30(5 + √5)))/4)^{1/5}.   (2.2.32)

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 800, 2026-12-03): both sides
0.673271499377839...  The value was transcribed as `(√5-1)/2 (3-√5)^{1/5}` (2.2.4's misread value) until
2026-12-03, which is false (S = 0.6733, that value 0.5856); see ERRATA.md, P1-2.2.4/2.2.5.

The statement asserts that the continued fraction *converges* to the printed
value, which is the source meaning of `S(q) = value`; the equation for the
limit value `S` follows (`entry_2_2_5_value`).

Proof: Conditional on the modular equation M35At at the CM point cmBase 3.
-/

namespace RNotes.PartI.Chapter02.Entry_2_2_5

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.SignedCMPairs

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi * Real.sqrt (3 / 5))

/-- The printed value. -/
noncomputable def value : ℝ :=
  ((-5 * Real.sqrt 5 - 3 + Real.sqrt (30 * (5 + Real.sqrt 5))) / 4) ^ ((1 : ℝ) / 5)


open RNotes.PartI.Chapter02.AlgebraicReciprocity (q K)

private theorem q25 : q (3*cmBase 3)=q₀ := by
  unfold q q₀
  rw [(cmBase_data 3 (by norm_num)).2.2]

/-- The conjugate endpoint reduction is local to avoid the import cycle
through SignedCMPairsEndpoints. -/
private theorem value_from_M35 (hM : M35At (cmBase 3)) : S q₀ = value := by
  have ha := (cmBase_data 3 (by norm_num)).1
  have hb : 0 < 3*cmBase 3 := mul_pos (by norm_num) ha
  have hk := (K_pair15 hM).2
  let u := (-5*Real.sqrt (5:ℝ)-3)/4
  let D := Real.sqrt (30*(5+Real.sqrt (5:ℝ)))/4
  have hK : K (3*cmBase 3)=11-2*u := by
    dsimp [u]
    linarith only [hk]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD2 : D^2=u^2+1 := by
    dsimp [D,u]
    rw [div_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h := S_radical_of_K (3*cmBase 3) u D hb hK hD hD2
  rw [q25] at h
  unfold value
  simpa only [u,D,← add_div] using h

/-- Entry 2.2.5: the approximants of `S(q₀)` converge to the printed value.
    Conditional on the modular equation M35At at the CM point cmBase 3. -/
theorem entry_2_2_5_of_M35 (hM : M35At (cmBase 3)) :
    Tendsto (srApprox q₀) atTop (nhds value) := by
  have ha := (cmBase_data 3 (by norm_num)).1
  have hb : 0 < 3*cmBase 3 := mul_pos (by norm_num) ha
  have ht := (RRRealConvergence.srApprox_tendsto_S
    (q (3*cmBase 3)) (nome_pos _) (nome_lt_one _ hb)).1
  rw [q25, value_from_M35 hM] at ht
  exact ht

/-- Entry 2.2.5 for the limit value `S(q₀)`.
    Conditional on the modular equation M35At at the CM point cmBase 3. -/
theorem entry_2_2_5_value_of_M35 (hM : M35At (cmBase 3)) :
    S q₀ = value :=
  value_from_M35 hM

/-- Open: the modular input `M35At (cmBase 3)` for this entry. It was declared as an `axiom` (after its use, so
the module did not compile) until 2026-12-03; it is now an ordinary unproved theorem. -/
theorem M35At_axiom : M35At (cmBase 3) := by
  exact M35At_cmBase3

/-- Entry 2.2.5: the approximants of `S(q₀)` converge to the printed value.
    Uses the open theorem M35At_axiom for the modular equation. -/
theorem entry_2_2_5 : Tendsto (srApprox q₀) atTop (nhds value) :=
  entry_2_2_5_of_M35 M35At_axiom

/-- Entry 2.2.5 for the limit value `S(q₀)`.
    Uses the open theorem M35At_axiom for the modular equation. -/
theorem entry_2_2_5_value : S q₀ = value :=
  S_eq_of_tendsto entry_2_2_5


end RNotes.PartI.Chapter02.Entry_2_2_5


