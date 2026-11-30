-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integral_centered_polynomial_high023
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:43:30.921036+00:00
-- url     : https://prove2.me/submissions/d9d5ba8d-4b34-44d7-954d-4b8c3411ed00

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Theorems.hex_22.hex_cf.Thm_SoberonConvexBody_Cells_signCharacter_on_frame
import Theorems.hex_d9.hex_18.Thm_SoberonConvexBody_SphereGeometry_integral_character_framePolynomial_high023
import Theorems.hex_af.hex_e8.Thm_SoberonConvexBody_SphereGeometry_integral_comp_sphereMap
import Theorems.hex_da.hex_43.Thm_SoberonConvexBody_Tensors_IsONFrame_toIsometry_apply


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (tau : Real) (q : Fin 4 -> V) (hq : Tensors.IsONFrame q) :
    (∫ u : UnitSphere,
      Cells.signCharacter ⟨ q, fun _ => 0 ⟩ {0,2,3} (u : V) *
        Tensors.tensorPolynomial tau (u : V) ∂ sphereVolume) =
      6 * coordinateMoment {0,2,3} * Tensors.A tau (q 0) (q 2) (q 3) := by
  rw [← integral_comp_sphereMap hq.toIsometry]
  simp_rw [sphereMap_coe, Cells.signCharacter_on_frame,
    Tensors.IsONFrame.toIsometry_apply]
  exact integral_character_framePolynomial_high023 tau q
end SoberonConvexBody.SphereGeometry
