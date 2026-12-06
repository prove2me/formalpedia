-- Prove2me | Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
-- name    : RNotes_Upstream_RogersRamanujan
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:04:05.007604+00:00
-- url     : https://prove2.me/theorems/91139b40-e695-5a2e-93de-e410630fb17a
-- title:
--   Lost Notebook formalization support module Upstream.RogersRamanujan
-- statement:
--   Support module `RNotes.Upstream.RogersRamanujan` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.RogersRamanujan of the rnote repository at 70aab5fc.

import Definitions.hex_c5.hex_dd.Def_RNotesQseries_Chapter07_RRStep5
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited Rogers--Ramanujan facade

The pinned q-series dependency proves the first Rogers--Ramanujan identity
by Schur's finite recurrence and two Tannery limits.  This facade exposes its
analytic series and mod-five product factors in the notation used by RNotes.
-/

namespace RNotes.Upstream

noncomputable abbrev rogersRamanujanFirstSeries (q : ℂ) : ℂ :=
  RNotesQseries.PartII.Ch07.rrJInf 1 q

noncomputable abbrev modFiveProduct (q : ℂ) (k : ℕ) : ℂ :=
  ∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor q k n

/-- The upstream `J(1,q)` series is the first Rogers--Ramanujan sum. -/
theorem rogersRamanujanFirstSeries_eq_tsum (q : ℂ) :
    rogersRamanujanFirstSeries q =
      ∑' n : ℕ, q ^ (n * n) / finiteQPochhammer q n := by
  unfold rogersRamanujanFirstSeries
    RNotesQseries.PartII.Ch07.rrJInf
  apply tsum_congr
  intro n
  rw [RNotesQseries.PartII.Ch07.rrJTerm_eq]
  simp

/-- A mod-five factor product is the corresponding analytic q-Pochhammer. -/
theorem modFiveProduct_eq_qPochhammer (q : ℂ) (k : ℕ) :
    modFiveProduct q k = qPochhammerInfinity (q ^ k) (q ^ 5) := by
  unfold modFiveProduct qPochhammerInfinity
  apply tprod_congr
  intro n
  simp only [RNotesQseries.PartI.Ch04.rrMod5Factor,
    qPochhammerFactor, pow_add, pow_mul]

/-- Euler's product in the dependency is the analytic `(q;q)_infinity`. -/
theorem eulerPentagonalInfiniteProduct_eq_qPochhammer (q : ℂ) :
    RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct q =
      qPochhammerInfinity q q := by
  unfold RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct
    RNotesQseries.PartI.Ch04.eulerPentagonalProductFactor
    qPochhammerInfinity
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor, pow_succ']

/-- The five residue products reconstruct `(q;q)_infinity`. -/
theorem qPochhammerInfinity_self_eq_modFiveProducts
    (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q =
      modFiveProduct q 1 * modFiveProduct q 2 *
        modFiveProduct q 3 * modFiveProduct q 4 *
          modFiveProduct q 5 := by
  rw [← eulerPentagonalInfiniteProduct_eq_qPochhammer]
  exact RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct_eq_mod5_regroup q hq

/-- The first Rogers--Ramanujan identity in multiplicative form. -/
theorem rogersRamanujan_first
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rogersRamanujanFirstSeries q * modFiveProduct q 1 *
        modFiveProduct q 4 = 1 :=
  RNotesQseries.PartII.Ch07.rogersRamanujan_first q hq hq0

end RNotes.Upstream


