-- Prove2me | Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
-- name    : RNotes_PartI_Chapter14_Statements
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:19:28.163595+00:00
-- url     : https://prove2.me/theorems/cb58ca33-76ad-54df-aeca-a827a45e95fa
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Statements
-- statement:
--   Support module `RNotes.PartI.Chapter14.Statements` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Statements of the rnote repository at 10f18208.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 14: theta-integral statements

Source: Andrews--Berndt, printed pp.314--325 (PDF pp.317--328),
Entries 14.3.1--14.3.7 and 14.4.1--14.4.2.  The three indefinite
integrals are represented by their printed logarithmic-derivative equations;
this records the undetermined integration constant rather than inventing one.
-/

namespace RNotes.PartI.Chapter14

open RNotes MeasureTheory intervalIntegral
open scoped BigOperators

noncomputable def phi (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n ^ 2)
noncomputable def psi (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)
noncomputable def fMinus (q : ℂ) : ℂ := qPochhammerInfinity q q
noncomputable def R (q : ℝ) : ℝ :=
  Real.rpow q (1 / 5) *
    (qPochhammerInfinity q (q ^ 5) * qPochhammerInfinity (q ^ 4) (q ^ 5) /
      (qPochhammerInfinity (q ^ 2) (q ^ 5) * qPochhammerInfinity (q ^ 3) (q ^ 5))).re

def domain (q : ℝ) : Prop := 0 < q ∧ q < 1
def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

noncomputable def weightedProduct (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1)) ^ ((n + 1 : ℤ) * chi3 (n + 1))

/- Printed p.314 / PDF p.317. -/
/-- `AB-LN-P1-C14-ENTRY-14.03.01-P01`. -/
noncomputable def entry_14_3_1 (q : ℝ) : Prop := domain q →
  phi (-(q : ℂ) ^ 3) / phi (-(q : ℂ)) =
    Complex.exp (2 * ∫ t in (0 : ℝ)..q, psi t ^ 2 * psi (t ^ 3) ^ 2)

/- Printed pp.315--316 / PDF pp.318--319. -/
/-- `AB-LN-P1-C14-ENTRY-14.03.02-P01`; source indefinite integral.
One antiderivative works throughout the printed real domain. -/
noncomputable def entry_14_3_2 : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ q : ℝ, domain q →
      HasDerivAt F (phi q ^ 2 * phi (q ^ 3) ^ 2 / q) q) ∧
    ∀ q : ℝ, domain q →
      (Real.rpow q (1 / 4) : ℂ) * psi (-(q : ℂ) ^ 3) / psi (-(q : ℂ)) =
        Complex.exp (F q / 4)

/- Printed p.316 / PDF p.319. -/
/-- `AB-LN-P1-C14-ENTRY-14.03.03-P01`. -/
noncomputable def entry_14_3_3 : Prop := ∀ q : ℝ, domain q →
  psi (-(q : ℂ)) / psi q =
    Complex.exp (-2 * ∫ t in (0 : ℝ)..q, psi (t ^ 2) ^ 4)

/- Printed pp.316--317 / PDF pp.319--320. -/
/-- `AB-LN-P1-C14-ENTRY-14.03.04-P01`; source indefinite integral. -/
noncomputable def entry_14_3_4 : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ q : ℝ, domain q → HasDerivAt F (phi q ^ 4 / q) q) ∧
    ∀ q : ℝ, domain q →
      psi (-(q : ℂ)) / psi ((q : ℂ) ^ 2) =
        (Real.rpow q (1 / 8) : ℂ) * Complex.exp (-F q / 8)

/- Printed p.318 / PDF p.321. -/
/-- `AB-LN-P1-C14-ENTRY-14.03.05-P01`; source indefinite integral. -/
noncomputable def entry_14_3_5 : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ q : ℝ, domain q → HasDerivAt F
      (fMinus q ^ 9 / (q * fMinus (q ^ 3) ^ 3)) q) ∧
    ∀ q : ℝ, domain q →
      (Real.rpow q (1 / 9) : ℂ) * weightedProduct q = Complex.exp (F q / 9)

/-- The fixed constant `C = 3√3 L(2,χ)/4π` in (14.3.2), with
`χ(n) = (n/3)`. -/
noncomputable def constantC : ℝ :=
  3 * Real.sqrt 3 / (4 * Real.pi) *
    ∑' n : ℕ, (chi3 (n + 1) : ℝ) / (n + 1 : ℝ) ^ 2

/- Printed pp.318--322 / PDF pp.321--325. -/
/-- `AB-LN-P1-C14-ENTRY-14.03.06-P01`; `C` is fixed by (14.3.2). -/
noncomputable def entry_14_3_6 : Prop := ∀ q : ℝ, domain q →
  (Real.rpow q (1 / 9) : ℂ) * weightedProduct q =
    Complex.exp (-constantC - (1 / 9 : ℝ) * ∫ t in q..1,
      fMinus t ^ 9 / (fMinus (t ^ 3) ^ 3 * t))

/- Printed p.322 / PDF p.325. -/
/-- The fixed cube root of unity in Entry 14.3.7. -/
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `AB-LN-P1-C14-ENTRY-14.03.07-P01`; the source assumes real `q`. -/
noncomputable def entry_14_3_7 (q : ℝ) : Prop := domain q →
  (∏' n : ℕ, ((1 - (q : ℂ) ^ (n + 1) * omega) /
      (1 - (q : ℂ) ^ (n + 1) * omega ^ 2)) ^ (n + 1)) =
    Complex.exp (-(omega - omega ^ 2) * ∫ t in (0 : ℝ)..q,
      fMinus (t ^ 3) ^ 9 / fMinus t ^ 3)

/- Printed p.323 / PDF p.326. -/
/-- `AB-LN-P1-C14-ENTRY-14.04.01-P01`. -/
noncomputable def entry_14_4_1 (q : ℝ) : Prop := domain q →
  R q = ((Real.sqrt 5 - 1) / 2 : ℝ) *
    Complex.exp (-(1 / 5 : ℝ) * ∫ t in q..1,
      fMinus t ^ 5 / (fMinus (t ^ 5) * t))

/- Printed p.325 / PDF p.328. -/
/-- `AB-LN-P1-C14-ENTRY-14.04.02-P01`.  The displayed formula is recorded
with the editorially corrected integration-variable form `f(-t^(1/5))` in
the integrand; no additional free root parameter is introduced. -/
noncomputable def entry_14_4_2 (q : ℝ) : Prop :=
  0 ≤ q ∧ q < 1 →
  R q = (Real.sqrt 5 - 1) / 2 - Real.sqrt 5 /
    (1 + (3 + Real.sqrt 5) / 2 * Complex.exp ((1 / Real.sqrt 5) *
      ∫ t in (0 : ℝ)..q, fMinus t ^ 5 /
        (fMinus (Real.rpow t (1 / 5)) * Real.rpow t (4 / 5))))

end RNotes.PartI.Chapter14


