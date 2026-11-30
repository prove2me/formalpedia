-- Prove2me | solution 1 for LiCriterion.li_pos_implies_rh
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:52.178369+00:00
-- url     : https://prove2.me/submissions/f6f8b158-6308-4432-80ec-ecff2bbdbdc7

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_fb.hex_12.Thm_LiCriterion_positivity_implies_RH


set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hpos : ∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re) :
    ∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1/2 := by
  intro s hζ hstrip
  exact positivity_implies_RH hpos s hζ hstrip
end LiCriterion
