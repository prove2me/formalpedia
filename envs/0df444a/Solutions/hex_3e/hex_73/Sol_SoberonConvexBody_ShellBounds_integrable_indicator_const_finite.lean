-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.integrable_indicator_const_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:51.613491+00:00
-- url     : https://prove2.me/submissions/fe1ae427-c019-42c6-a111-aca6c33592f3

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (A : Set E4) (hA : MeasurableSet A)
    (hfin : volume A ≠ ⊤) (a : Real) :
    Integrable (A.indicator (fun _ : E4 => a)) volume := by
  letI : Fact (volume A < ⊤) := ⟨lt_top_iff_ne_top.mpr hfin⟩
  letI : IsFiniteMeasure (volume.restrict A) := MeasureTheory.Restrict.isFiniteMeasure volume
  rw [integrable_indicator_iff hA]
  exact integrable_const a
end SoberonConvexBody.ShellBounds
