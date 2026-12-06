-- Prove2me | Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries
-- name    : RNotes_PartIII_Basic_QSeries
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:38:54.514104+00:00
-- url     : https://prove2.me/theorems/6af0d1ed-614a-5c7a-a30a-9fca568056b5
-- title:
--   Lost Notebook formalization support module PartIII.Basic.QSeries
-- statement:
--   Support module `RNotes.PartIII.Basic.QSeries` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Basic.QSeries of the rnote repository at 10f18208.

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Basic.QSeries

/-- The infinite q-Pochhammer symbol (a; q)_∞ = ∏_{n=0}^∞ (1 - a*q^n). -/
noncomputable def qPochhammerInf (a q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - a * q ^ n)

/-- The q-Pochhammer symbol with base q^k: (a; q^k)_∞. -/
noncomputable def qPochhammerInfPow (a q : ℂ) (k : ℕ) : ℂ :=
  ∏' n : ℕ, (1 - a * q ^ (k * n))

/-- The Euler product (q; q)_∞. -/
noncomputable def eulerProduct (q : ℂ) : ℂ :=
  qPochhammerInf q q

end QSeries


