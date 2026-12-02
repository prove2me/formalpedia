-- Prove2me | solution 1 for SquareMaximality.Boundary.normalizedHullPenalty_of_componentwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:16.883821+00:00
-- url     : https://prove2.me/submissions/b3604407-ea65-4a24-8c2f-c09724100943

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Theorems.hex_06.hex_da.Thm_SquareMaximality_Boundary_HullFactorData_normalizedHullBound
import Theorems.hex_e3.hex_b2.Thm_SquareMaximality_normalizedHull_bound_of_height_one
import Theorems.hex_28.hex_63.Thm_SquareMaximality_normalizedHull_bound_of_width_one


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {κ : ℝ} (h : ComponentwiseHullInputs κ) :
    NormalizedHullPenalty κ := by
  intro S r s hconn hHull
  by_cases hr : r = 1
  · subst r
    exact normalizedHull_bound_of_width_one κ hHull hconn
  by_cases hs : s = 1
  · subst s
    exact normalizedHull_bound_of_height_one κ hHull hconn
  have hrpos : 0 < r := hHull.1
  have hspos : 0 < s := hHull.2.1
  have hr2 : 2 ≤ r := by omega
  have hs2 : 2 ≤ s := by omega
  rcases h hconn hHull hr2 hs2 with ⟨d⟩
  exact d.normalizedHullBound
end SquareMaximality.Boundary
