-- Prove2me | solution 1 for SquareMaximality.Boundary.HullFactorData.vacancy_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:44.341336+00:00
-- url     : https://prove2.me/submissions/40b96f0f-5293-4fa6-89d9-8411fe71bb40

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.HullFactorData
variable {κ : ℝ} {S : Finset Point} {r s : ℕ}
namespace SquareMaximality.Boundary.HullFactorData
theorem _root_.solution (d : HullFactorData κ S r s) :
    (rectangle 0 0 r s \ S).card =
      d.boundary.card + ∑ i, (d.interior i).card := by
  rw [d.partition, Finset.card_union_of_disjoint d.boundary_disjoint,
    Finset.card_biUnion d.interior_pairwise]
end SquareMaximality.Boundary.HullFactorData
