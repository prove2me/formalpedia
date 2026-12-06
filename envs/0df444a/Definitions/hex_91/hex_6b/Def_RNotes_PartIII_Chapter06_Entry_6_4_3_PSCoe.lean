-- Prove2me | Definitions.hex_91.hex_6b.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_PSCoe
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_PSCoe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:57:31.118286+00:00
-- url     : https://prove2.me/theorems/916b7e79-a2ed-5e42-98c2-7e9b70de1116
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_PSCoe
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_PSCoe` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_PSCoe of the rnote repository at 10f18208.

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Coercion of rational power series to complex power series by coefficientwise
casting (`PowerSeries.map (algebraMap ℚ ℂ)`).  It lets the Entry 6.4.3 statements
written as `(PowerSeries.coeff n p : ℂ)` with `p : PowerSeries ℚ` elaborate; the
lemma `coeff_ratPSCoe643` shows the result is exactly the cast coefficient.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

noncomputable instance ratPSCoe643 : Coe (PowerSeries ℚ) (PowerSeries ℂ) :=
  ⟨PowerSeries.map (algebraMap ℚ ℂ)⟩

theorem ratPSCoe643_def (p : PowerSeries ℚ) :
    ((p : PowerSeries ℚ) : PowerSeries ℂ) = PowerSeries.map (algebraMap ℚ ℂ) p := rfl

@[simp] theorem coeff_ratPSCoe643 (n : ℕ) (p : PowerSeries ℚ) :
    PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) p) =
      ((PowerSeries.coeff n p : ℚ) : ℂ) := by
  rw [PowerSeries.coeff_map]
  rfl

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


