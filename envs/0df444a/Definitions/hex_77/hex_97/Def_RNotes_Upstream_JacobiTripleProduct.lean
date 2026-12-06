-- Prove2me | Definitions.hex_77.hex_97.Def_RNotes_Upstream_JacobiTripleProduct
-- name    : RNotes_Upstream_JacobiTripleProduct
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:05:21.352619+00:00
-- url     : https://prove2.me/theorems/77970df1-f55f-5863-b71e-5d2aa5591a8f
-- title:
--   Lost Notebook formalization support module Upstream.JacobiTripleProduct
-- statement:
--   Support module `RNotes.Upstream.JacobiTripleProduct` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.JacobiTripleProduct of the rnote repository at 163a232e.

import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited Jacobi triple-product facade

This module isolates the large Chapter 3 dependency.  The public theorem below
is the only upstream analytic result used by the direct Ramanujan-theta bridge.
-/

namespace RNotes.Upstream

noncomputable abbrev jacobiInfiniteProduct (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteProduct q z

noncomputable abbrev jacobiInfiniteSeries (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteSeries q z

theorem jacobiTripleProduct (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiInfiniteProduct q z = jacobiInfiniteSeries q z :=
  RNotesQseries.PartI.Ch02.jacobiTripleProduct q z hq hz

theorem jacobiInfiniteProduct_eq_tprod_natFactor (q z : ℂ) :
    jacobiInfiniteProduct q z =
      ∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductNatFactor q z n :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteProduct_eq_tprod_natFactor q z

end RNotes.Upstream


