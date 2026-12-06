-- Prove2me | Definitions.hex_ad.hex_7d.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EtaProduct
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_EtaProduct
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:30.844206+00:00
-- url     : https://prove2.me/theorems/ad7d29f4-6fb4-509b-976c-3dd7219bbfea
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_EtaProduct
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_EtaProduct` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_EtaProduct of the rnote repository at 70aab5fc.

import Definitions.hex_ea.hex_02.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_PeriodHelpers
import Definitions.hex_ed.hex_a9.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerAnalytic
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED SOURCE CANDIDATE, NOT RUN.
The first two imports name intended integration destinations of already supplied
candidates. This is only the eta/Euler representation bridge, not the S/T modular
transformation proof assigned to the lead's period formalization sprint.
The exact pinned definition uses qParam 24, an exponential, so no fractional
complex-power convention is introduced.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

open scoped BigOperators

noncomputable def q643 (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

/-- The 24th eta power has the exact Euler product normalization. -/
theorem eta24_eq_q_mul_eulerDisk643 (z : ℂ) :
    eta24 z = q643 z * eulerDisk643 (q643 z) ^ 24 := by
  have hphase : Function.Periodic.qParam 24 z ^ 24 = q643 z := by
    unfold Function.Periodic.qParam q643
    rw [← Complex.exp_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    norm_num <;> ring
  have hprod : (∏' n : ℕ, (1 - ModularForm.eta_q n z)) =
      eulerDisk643 (q643 z) := by
    unfold eulerDisk643
    apply tprod_congr
    intro n
    simp [ModularForm.eta_q, Function.Periodic.qParam, q643]
  rw [eta24, ModularForm.eta, mul_pow, hphase, hprod]

/-- The natural power needed for the quotient denominator. -/
theorem eta_pow_24_mul643 (z : ℂ) (s : ℕ) :
    ModularForm.eta z ^ (24 * s) =
      q643 z ^ s * eulerDisk643 (q643 z) ^ (24 * s) := by
  simpa only [eta24, mul_pow, ← pow_mul] using
    congrArg (fun w : ℂ => w ^ s) (eta24_eq_q_mul_eulerDisk643 z)

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


