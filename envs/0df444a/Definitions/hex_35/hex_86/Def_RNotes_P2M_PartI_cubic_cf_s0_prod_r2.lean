-- Prove2me | Definitions.hex_35.hex_86.Def_RNotes_P2M_PartI_cubic_cf_s0_prod_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s0_prod_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:32:31.091677+00:00
-- url     : https://prove2.me/theorems/3586cd71-bc95-5a14-b28d-b9447642e620
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s0_prod
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s0_prod` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s0_prod of the rnote repository at 702b352d.

import Definitions.hex_f1.hex_1a.Def_RNotes_P2M_PartI_cubic_cf_s0_jtp_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- Lemma 53: `S_0(q) = (-q;q^2)_∞ (q^3,q^3,q^6;q^6)_∞ / (q^2;q^2)_∞`. -/
theorem S0_product (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    S0 q = RNotes.qPochhammerInfinity (-q) (q^2) *
      (RNotes.qPochhammerInfinity (q^3) (q^6) * RNotes.qPochhammerInfinity (q^3) (q^6) *
        RNotes.qPochhammerInfinity (q^6) (q^6)) /
      RNotes.qPochhammerInfinity (q^2) (q^2) := by
  rw [S0_limit_bilateral q hq hq1, S0_bilateral_JTP q hq hq1]
  ring

end
end RamanujanLostNotebook.PartI


