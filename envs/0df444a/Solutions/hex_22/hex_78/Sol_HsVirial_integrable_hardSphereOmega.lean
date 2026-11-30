-- Prove2me | solution 1 for HsVirial.integrable_hardSphereOmega
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:01.129407+00:00
-- url     : https://prove2.me/submissions/764f6bdc-32b4-4649-bd7f-571a70135db7

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_57.hex_9c.Thm_HsVirial_measurable_hardSphereOmega
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_d0.hex_e8.Thm_HsVirial_hardSphereOmega_zero_of_not_mem_closedBall
import Theorems.hex_91.hex_57.Thm_HsVirial_norm_mayerKernel_real_le_card
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k] :
    Integrable (hardSphereOmega (k := k) (d := d))
      (volume : Measure (HardSphereConfiguration k d)) := by
  have hball : (volume : Measure (HardSphereConfiguration k d))
        (closedBall (0 : HardSphereConfiguration k d) (k : ℝ)) < ∞ :=
    (isCompact_closedBall (0 : HardSphereConfiguration k d) (k : ℝ)).measure_lt_top
  have hbound : ∀ r : HardSphereConfiguration k d,
      ‖hardSphereOmega r‖ ≤
        ((completeConnectedEdgeSubsets (V := Fin k)).card : ℝ) := by
    intro r
    simpa [hardSphereOmega] using
      (norm_mayerKernel_real_le_card
        (x := hardSphereActiveExact r))
  have h_on : IntegrableOn (hardSphereOmega (k := k) (d := d))
      (closedBall (0 : HardSphereConfiguration k d) (k : ℝ))
      (volume : Measure (HardSphereConfiguration k d)) :=
    IntegrableOn.of_bound hball
      (measurable_hardSphereOmega.aestronglyMeasurable.restrict)
      ((completeConnectedEdgeSubsets (V := Fin k)).card : ℝ)
      (Filter.Eventually.of_forall hbound)
  exact h_on.integrable_of_forall_notMem_eq_zero
    (fun r hr => hardSphereOmega_zero_of_not_mem_closedBall hr)
end HsVirial
