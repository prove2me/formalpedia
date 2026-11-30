-- Prove2me | solution 1 for LiCriterion.biconditional_rh_li_of_hadamard_order_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:24:44.01555+00:00
-- url     : https://prove2.me/submissions/44e0c3a7-e828-4834-b072-20be8835703d

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Theorems.hex_9c.hex_db.Thm_LiCriterion_biconditional_rh_li_of_weighted_standard_hypotheses
import Theorems.hex_40.hex_5b.Thm_LiCriterion_xi_factorization_prod_with_multiplicity_of_hadamard_order_one
import Theorems.hex_77.hex_f1.Thm_LiCriterion_xi_weighted_genus_one_of_hadamard_order_one


set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    (RiemannHypothesis ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by
  exact biconditional_rh_li_of_weighted_standard_hypotheses
    (xi_weighted_genus_one_of_hadamard_order_one hfinite horder)
    (xi_factorization_prod_with_multiplicity_of_hadamard_order_one hfinite horder)
end LiCriterion
