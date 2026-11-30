-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_stdLattice_isDIntegral_4ea5364f09a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:25.841078+00:00
-- url     : https://prove2.me/submissions/1a2a50ff-02ae-4f98-8ca6-2f6401d9b1af

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Theorems.hex_eb.hex_78.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_stdLattice_le_intCoords_b19693fdb108
import Theorems.hex_7d.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isLattice_stdLattice_53a5bf7d5ca4
import Theorems.hex_3b.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isIntegral_h_of_coords_87c46eb00623

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
theorem _root_.solution :
    IsDIntegral (hypPlane E)
      ((stdLattice E 2).toAddSubgroup.relIndex (dual (hypPlane E) (stdLattice E 2)).toAddSubgroup)
      (stdLattice E 2) := by
  refine ⟨isLattice_stdLattice, fun x hx y hy => ?_, le_rfl⟩
  refine isIntegral_h_of_coords _ (fun i j => ?_) (stdLattice_le_intCoords hx)
    (stdLattice_le_intCoords hy)
  fin_cases i <;> fin_cases j <;> simp [hypPlane, isIntegral_zero, isIntegral_one]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
