-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.aedisjoint_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:51:35.763792+00:00
-- url     : https://prove2.me/submissions/32b906e5-6670-4b9d-8ab3-b64e967aa178

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Theorems.hex_26.hex_6c.Thm_HumanVerification_CauchyCrofton_edge_inter_subset_pair
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
attribute [local ext] NRR.Geometry.ConvexBody.ext



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j k : Fin A.m} (hjk : j ≠ k) :
    AEDisjoint (μH[1] : Measure Point2) (edge K A (j : ℤ)) (edge K A (k : ℤ)) := by
  have :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff Point2 zero_lt_one
  have hsub := edge_inter_subset_pair h0 (j := (j : ℤ)) (k := (k : ℤ))
    (by positivity) (by exact_mod_cast j.isLt) (by positivity) (by exact_mod_cast k.isLt)
    (by
      intro hcon
      apply hjk
      have hnat : (j : ℕ) = (k : ℕ) := by exact_mod_cast hcon
      exact Fin.ext hnat)
  show μH[1] (edge K A (j : ℤ) ∩ edge K A (k : ℤ)) = 0
  refine measure_mono_null hsub ?_
  rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
end HumanVerification.CauchyCrofton
