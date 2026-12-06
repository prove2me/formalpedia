-- Prove2me | Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
-- name    : RNotes_Upstream_QSeries
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:56:23.901356+00:00
-- url     : https://prove2.me/theorems/85e60a23-5525-5d32-b9d4-b457c99f23b7
-- title:
--   Lost Notebook formalization support module Upstream.QSeries
-- statement:
--   Support module `RNotes.Upstream.QSeries` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.QSeries of the rnote repository at 163a232e.

import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Thin facade over the pinned public q-series dependency

Only declarations whose statements and axiom closures have been audited should
be re-exported here. Adding an alias is therefore a review action, not a
convenience import.
-/

namespace RNotes.Upstream

abbrev finiteQPochhammer {R : Type*} [CommRing R] (q : R) : ℕ → R :=
  RNotesQseries.qPochhammer q

abbrev finiteQPoch {R : Type*} [CommRing R] (a q : R) : ℕ → R :=
  RNotesQseries.qPoch a q

abbrev gaussianBinomial {R : Type*} [CommSemiring R] (q : R) : ℕ → ℕ → R :=
  RNotesQseries.gaussianBinom q

theorem finiteQPoch_zero {R : Type*} [CommRing R] (a q : R) :
    finiteQPoch a q 0 = 1 :=
  RNotesQseries.qPoch_zero a q

theorem finiteQPoch_succ {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    finiteQPoch a q (n + 1) = finiteQPoch a q n * (1 - a * q ^ n) := by
  simpa [Nat.succ_eq_add_one] using RNotesQseries.qPoch_succ a q n

end RNotes.Upstream


