-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isIntegral_h_of_coords_87c46eb00623
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:44:47.917973+00:00
-- url     : https://prove2.me/submissions/e0492f50-b443-40df-962e-6c5dd2be6ae5

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex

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
theorem _root_.solution (V : HermSpace E N) (hJ : ∀ i j, IsIntegral ℤ (V.J i j))
    {x y : Fin N → E} (hx : ∀ i, IsIntegral ℤ (x i)) (hy : ∀ i, IsIntegral ℤ (y i)) :
    IsIntegral ℤ (V.h x y) := by
  unfold HermSpace.h ReciprocityTheory.ChartRestriction.G.SA.hf
  refine IsIntegral.sum _ (fun i _ => IsIntegral.sum _ (fun j _ => ?_))
  refine ((hx i).mul (hJ i j)).mul ?_
  simpa using (hy j).map (conjE E).toIntAlgHom
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
