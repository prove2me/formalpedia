-- Prove2me | Definitions.hex_99.hex_08.Def_RNotes_P2M_PartI_cubic_cf_s1_prod_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s1_prod_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:32:06.730988+00:00
-- url     : https://prove2.me/theorems/9908011c-3ee5-5e57-a945-0479f6bf0728
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s1_prod
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s1_prod` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s1_prod of the rnote repository at 702b352d.

import Definitions.hex_f4.hex_db.Def_RNotes_P2M_PartI_cubic_cf_s1_jtp_r2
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

/-- Lemma 48: `S_1(q) = (-q;q^2)_∞ (q,q^5,q^6;q^6)_∞ / (q^2;q^2)_∞`. -/
theorem S1_product (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    S1 q = RNotes.qPochhammerInfinity (-q) (q^2) *
      (RNotes.qPochhammerInfinity q (q^6) * RNotes.qPochhammerInfinity (q^5) (q^6) *
        RNotes.qPochhammerInfinity (q^6) (q^6)) /
      RNotes.qPochhammerInfinity (q^2) (q^2) := by
  have hQ : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hhead : RNotes.qPochhammerInfinity (-q) (q^2) =
      (1+q) * RNotes.qPochhammerInfinity (-(q^3)) (q^2) := by
    rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift (-q) (q^2) hQ 1]
    simp only [RNotes.finiteQPoch_eq_prod_range, Finset.prod_range_one]
    ring_nf
  rw [S1_limit_unilateral q hq hq1, S1_unilateral_eq_bilateral q hq hq1,
    S1_bilateral_JTP q hq hq1, hhead]
  ring

end
end RamanujanLostNotebook.PartI


