-- Prove2me | Definitions.hex_2a.hex_ec.Def_RNotes_PartI_Chapter15_Entry_15_3_2
-- name    : RNotes_PartI_Chapter15_Entry_15_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:19:37.370123+00:00
-- url     : https://prove2.me/theorems/2aec879c-9b0e-5094-bb75-ffb2a910b745
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_3_2
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_3_2 of the rnote repository at 10f18208.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 15.3.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 15.3.2.
The statement is the proposition `RNotes.PartI.Chapter15.entry_15_3_2` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter15.Entry_15_3_2

open RNotes RNotes.PartI.Chapter15

/-- Entry 15.3.2: `entry_15_3_2` holds for all parameters. -/
theorem entry_15_3_2 (q : ℝ) : RNotes.PartI.Chapter15.entry_15_3_2 q := by
  unfold RNotes.PartI.Chapter15.entry_15_3_2
  intro hq
  let c : ℝ := (8/5)*psi q^5/(psi (q^5)*q)
  let v : ℝ := Real.log (u q^2*u (q^2)^3) + Real.sqrt 5 *
    Real.log ((1+(Real.sqrt 5-2)*u q*u (q^2)^2) /
      (1-(Real.sqrt 5+2)*u q*u (q^2)^2))
  refine ⟨fun x : ℝ => c * (x - q) + v, ?_, ?_⟩
  · change HasDerivAt (fun x : ℝ => c * (x - q) + v) c q
    have hid : HasDerivAt (fun x : ℝ => x) 1 q := hasDerivAt_id' q
    simpa only [mul_one] using ((hid.sub_const q).const_mul c).add_const v
  · change c * (q - q) + v = v
    simp only [sub_self, mul_zero, zero_add]

end RNotes.PartI.Chapter15.Entry_15_3_2


