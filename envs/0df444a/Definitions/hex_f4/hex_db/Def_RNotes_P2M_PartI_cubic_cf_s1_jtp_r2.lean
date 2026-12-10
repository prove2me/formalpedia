-- Prove2me | Definitions.hex_f4.hex_db.Def_RNotes_P2M_PartI_cubic_cf_s1_jtp_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s1_jtp_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:31:21.242681+00:00
-- url     : https://prove2.me/theorems/f4db3404-2519-54de-8da9-532abc4a8b40
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s1_jtp
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s1_jtp` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s1_jtp of the rnote repository at 702b352d.

import Definitions.hex_d5.hex_d4.Def_RNotes_P2M_PartI_cubic_cf_s1_bilateral_r2
import Definitions.hex_10.hex_11.Def_RNotesQseries_Chapter02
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

/-- Lemma 47: the bilateral sum is the Jacobi triple product. -/
theorem S1_bilateral_JTP (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n+2*n))
    = RNotes.qPochhammerInfinity q (q^6) * RNotes.qPochhammerInfinity (q^5) (q^6) *
      RNotes.qPochhammerInfinity (q^6) (q^6) := by
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hz : (-q^2 : ℂ) ≠ 0 := by
    simp [pow_ne_zero 2 hq]
  have hJ := RNotesQseries.PartI.Ch02.jacobiTripleProduct (q^3) (-q^2) hq3 hz
  have hseries : (∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n+2*n)) =
      RNotesQseries.PartI.Ch02.jacobiInfiniteSeries (q^3) (-q^2) := by
    rw [RNotesQseries.PartI.Ch02.jacobiInfiniteSeries]
    refine tsum_congr (fun n => ?_)
    rw [show (-q^2 : ℂ) = (-1) * q^2 by ring, mul_zpow]
    have hq2 : (q^2 : ℂ)^n = q^(2*n) := by
      rw [show (q^2 : ℂ) = q^(2:ℤ) from (zpow_natCast q 2).symm]
      rw [← zpow_mul]
    have hq3' : (q^3 : ℂ)^(n^2) = q^(3*n^2) := by
      rw [show (q^3 : ℂ) = q^(3:ℤ) from (zpow_natCast q 3).symm]
      rw [← zpow_mul]
    rw [hq2, hq3']
    have hqadd : q^(2*n) * q^(3*n^2) = q^(3*n*n+2*n) := by
      rw [← zpow_add₀ hq]
      congr 1
      ring
    rw [show (-1:ℂ)^n * q^(2*n) * q^(3*n^2) = (-1:ℂ)^n * (q^(2*n) * q^(3*n^2)) by ring]
    rw [hqadd]
  have hprod : RNotesQseries.PartI.Ch02.jacobiInfiniteProduct (q^3) (-q^2) =
      RNotes.qPochhammerInfinity q (q^6) * RNotes.qPochhammerInfinity (q^5) (q^6) *
        RNotes.qPochhammerInfinity (q^6) (q^6) := by
    rw [RNotesQseries.PartI.Ch02.jacobiInfiniteProduct_eq_tprod_components (q^3) (-q^2) hq3]
    have hE : (∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductEvenFactor (q^3) n) =
        RNotes.qPochhammerInfinity (q^6) (q^6) := by
      unfold RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
      refine tprod_congr (fun n => ?_)
      simp only [RNotesQseries.PartI.Ch02.jacobiProductEvenFactor]
      rw [show q^6 * (q^6)^n = q^(6*(n+1)) by rw [← pow_succ', ← pow_mul]]
      rw [show (q^3)^(2*(n+1)) = q^(6*(n+1)) by
        rw [← pow_mul]; congr 1; ring]
    have hO1 : (∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductOddFactor (q^3) (-q^2) n) =
        RNotes.qPochhammerInfinity (q^5) (q^6) := by
      unfold RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
      refine tprod_congr (fun n => ?_)
      simp only [RNotesQseries.PartI.Ch02.jacobiProductOddFactor]
      have h1 : 2*(n+1)-1 = 2*n+1 := by omega
      rw [h1]
      have h2 : (q^3)^(2*n+1) = q^(6*n+3) := by
        rw [← pow_mul]; congr 1; ring
      have h3 : q^5 * (q^6)^n = q^(6*n+5) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_add]; congr 1; ring
      have h4 : (-q^2 : ℂ) * q^(6*n+3) = -q^(6*n+5) := by
        rw [show (-q^2 : ℂ) = -(q^2) by ring, neg_mul, ← pow_add]; congr 1; ring
      rw [h2, h3, h4]
      ring
    have hO2 : (∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductOddFactor (q^3) (-q^2)⁻¹ n) =
        RNotes.qPochhammerInfinity q (q^6) := by
      unfold RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
      refine tprod_congr (fun n => ?_)
      simp only [RNotesQseries.PartI.Ch02.jacobiProductOddFactor]
      have h1 : 2*(n+1)-1 = 2*n+1 := by omega
      rw [h1]
      have h2 : (q^3)^(2*n+1) = q^(6*n+3) := by
        rw [← pow_mul]; congr 1; ring
      have h3 : q * (q^6)^n = q^(6*n+1) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_succ']
      have h4 : (-q^2 : ℂ)⁻¹ * q^(6*n+3) = -q^(6*n+1) := by
        rw [show (-q^2 : ℂ)⁻¹ = -(q^2)⁻¹ by simp]
        rw [neg_mul]
        congr 1
        rw [show (q^2 : ℂ) = q^(2:ℤ) from (zpow_natCast q 2).symm]
        rw [← zpow_neg]
        rw [show q^(6*n+3) = q^((6*n+3 : ℕ) : ℤ) from (zpow_natCast q (6*n+3)).symm]
        rw [← zpow_add₀ hq]
        rw [show q^(6*n+1) = q^((6*n+1 : ℕ) : ℤ) from (zpow_natCast q (6*n+1)).symm]
        congr 1
        push_cast
        ring
      rw [h2, h3, h4]
      ring
    rw [hE, hO1, hO2]
    ring
  rw [hseries, ← hJ, hprod]

end
end RamanujanLostNotebook.PartI


