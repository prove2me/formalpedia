-- Prove2me | solution 1 for LiCriterion.li_criterion_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:52:49.876554+00:00
-- url     : https://prove2.me/submissions/2916a6a9-6040-44c7-a2b7-9f87206c9125

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_25.hex_0e.Thm_LiCriterion_li_criterion_equiv_of_standard_hypotheses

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
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) :=
  li_criterion_equiv_of_standard_hypotheses hgenus hhad
end LiCriterion
