-- Prove2me | solution 1 for LiCriterion.li_criterion_equiv_of_standard_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:36:30.9158+00:00
-- url     : https://prove2.me/submissions/a230e09a-ef8a-4c82-a36e-77188c484887

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_8e.hex_ea.Thm_LiCriterion_paired_sum_formula_of_mtest_and_cauchy
import Theorems.hex_20.hex_aa.Thm_LiCriterion_li_equiv_from_sum_formula
import Theorems.hex_c3.hex_db.Thm_LiCriterion_separation_radius_exists_of_summable_inv_norm_sq


set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s) :
    ((∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1 / 2) ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by
  -- Build the paired sum formula from the standard analytic hypotheses.
  have hsum : ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero, liPairedSummand n ρ :=
    paired_sum_formula_of_mtest_and_cauchy hgenus
      (separation_radius_exists_of_summable_inv_norm_sq hgenus) zero_pairing hhad
  -- Plug into the forward/backward equivalence
  exact li_equiv_from_sum_formula hgenus hsum
end LiCriterion
