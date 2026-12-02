-- Prove2me | solution 1 for SquareMaximality.Boundary.HullFactorData.normalizedHullBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:30.39522+00:00
-- url     : https://prove2.me/submissions/e1104a9b-a95a-48d1-8513-06d572d48b0b

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Theorems.hex_41.hex_ba.Thm_SquareMaximality_Boundary_HullFactorData_vacancy_card

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.HullFactorData
variable {κ : ℝ} {S : Finset Point} {r s : ℕ}
namespace SquareMaximality.Boundary.HullFactorData
theorem _root_.solution (d : HullFactorData κ S r s) :
    Real.log (tau S : ℝ) - Real.log (tauRect r s : ℝ) ≤
      -κ * ((rectangle 0 0 r s \ S).card : ℝ) := by
  calc
    Real.log (tau S : ℝ) - Real.log (tauRect r s : ℝ) ≤
        (Real.log (tau (rectangle 0 0 r s \ d.boundary) : ℝ) -
          Real.log (tauRect r s : ℝ)) +
        ∑ i, (Real.log (tau (rectangle 0 0 r s \ d.interior i) : ℝ) -
          Real.log (tauRect r s : ℝ)) := d.componentProduct
    _ ≤ -κ * (d.boundary.card : ℝ) +
        ∑ i, (-κ * ((d.interior i).card : ℝ)) := by
      exact add_le_add d.boundaryFactor (Finset.sum_le_sum fun i _ => d.interiorFactor i)
    _ = -κ * ((rectangle 0 0 r s \ S).card : ℝ) := by
      rw [d.vacancy_card]
      push_cast
      rw [← Finset.mul_sum]
      ring
end SquareMaximality.Boundary.HullFactorData
