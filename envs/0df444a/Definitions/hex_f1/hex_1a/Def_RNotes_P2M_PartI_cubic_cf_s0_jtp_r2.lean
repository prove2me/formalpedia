-- Prove2me | Definitions.hex_f1.hex_1a.Def_RNotes_P2M_PartI_cubic_cf_s0_jtp_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s0_jtp_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:31:43.674803+00:00
-- url     : https://prove2.me/theorems/f11aba46-6df7-502d-8e8b-84b6f101fc17
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s0_jtp
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s0_jtp` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s0_jtp of the rnote repository at 702b352d.

import Definitions.hex_a1.hex_bc.Def_RNotes_P2M_PartI_cubic_cf_s0lim_r2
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

/-- Lemma 52: the bilateral `S_0` sum is the Jacobi triple product. -/
theorem S0_bilateral_JTP (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n))
    = RNotes.qPochhammerInfinity (q^3) (q^6) * RNotes.qPochhammerInfinity (q^3) (q^6) *
      RNotes.qPochhammerInfinity (q^6) (q^6) := by
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hz : (-1 : ℂ) ≠ 0 := by norm_num
  have hJ := RNotesQseries.PartI.Ch02.jacobiTripleProduct (q^3) (-1) hq3 hz
  have hseries : (∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n)) =
      RNotesQseries.PartI.Ch02.jacobiInfiniteSeries (q^3) (-1) := by
    rw [RNotesQseries.PartI.Ch02.jacobiInfiniteSeries]
    refine tsum_congr (fun n => ?_)
    have hq3' : (q^3 : ℂ)^(n^2) = q^(3*n*n) := by
      rw [show (q^3 : ℂ) = q^(3:ℤ) from (zpow_natCast q 3).symm]
      rw [← zpow_mul]
      congr 1
      ring
    rw [hq3']
  have hprod : RNotesQseries.PartI.Ch02.jacobiInfiniteProduct (q^3) (-1) =
      RNotes.qPochhammerInfinity (q^3) (q^6) * RNotes.qPochhammerInfinity (q^3) (q^6) *
        RNotes.qPochhammerInfinity (q^6) (q^6) := by
    rw [RNotesQseries.PartI.Ch02.jacobiInfiniteProduct_eq_tprod_components (q^3) (-1) hq3]
    have hE : (∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductEvenFactor (q^3) n) =
        RNotes.qPochhammerInfinity (q^6) (q^6) := by
      unfold RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
      refine tprod_congr (fun n => ?_)
      simp only [RNotesQseries.PartI.Ch02.jacobiProductEvenFactor]
      rw [show (q^3)^(2*(n+1)) = q^(6*(n+1)) by
        rw [← pow_mul]; congr 1; ring]
      rw [show q^6 * (q^6)^n = q^(6*(n+1)) by rw [← pow_succ', ← pow_mul]]
    have hO : (∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductOddFactor (q^3) (-1) n) =
        RNotes.qPochhammerInfinity (q^3) (q^6) := by
      unfold RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
      refine tprod_congr (fun n => ?_)
      simp only [RNotesQseries.PartI.Ch02.jacobiProductOddFactor]
      have h1 : 2*(n+1)-1 = 2*n+1 := by omega
      rw [h1]
      have h2 : (q^3)^(2*n+1) = q^(6*n+3) := by
        rw [← pow_mul]; congr 1; ring
      have h3 : q^3 * (q^6)^n = q^(6*n+3) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_add]; congr 1; ring
      rw [h2, h3]
      ring
    have hO' : (∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductOddFactor (q^3) (-1)⁻¹ n) =
        RNotes.qPochhammerInfinity (q^3) (q^6) := by
      rw [show (-1:ℂ)⁻¹ = -1 by norm_num]
      exact hO
    rw [hE, hO, hO']
    ring
  rw [hseries, ← hJ, hprod]

end
end RamanujanLostNotebook.PartI


