-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.measurableSet_radialBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:13.71159+00:00
-- url     : https://prove2.me/submissions/d338945c-7f7a-4b14-977d-75498fe609f5

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (a b : Real) : MeasurableSet (radialBand a b) := by
  have hpow : Measurable fun r : Radius => (r : Real) ^ 4 := (continuous_subtype_val.pow 4).measurable
  exact (measurableSet_lt measurable_const hpow).inter
    (measurableSet_le hpow measurable_const)
end SoberonConvexBody.ShellBounds
