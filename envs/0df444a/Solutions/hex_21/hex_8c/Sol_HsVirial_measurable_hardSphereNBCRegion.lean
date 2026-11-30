-- Prove2me | solution 1 for HsVirial.measurable_hardSphereNBCRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:15.846257+00:00
-- url     : https://prove2.me/submissions/3ef36bc4-ff95-4209-bdfc-7281f0071438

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
import Theorems.hex_93.hex_80.Thm_HsVirial_measurable_hardSphereActiveExact_edge
import Theorems.hex_9b.hex_1c.Thm_HsVirial_measurable_finite_bool_comp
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

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    MeasurableSet (nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := d)) T) := by
  have hactive : ∀ e, Measurable
      (fun r : HardSphereConfiguration k d => hardSphereActiveExact r e) :=
    fun e => measurable_hardSphereActiveExact_edge e
  have hq : Measurable
      (fun r : HardSphereConfiguration k d =>
        IsExplicitNBCTree (overlapGraph (hardSphereActiveExact r)) T) :=
    measurable_finite_bool_comp
      (active := fun r : HardSphereConfiguration k d => hardSphereActiveExact r)
      hactive (fun p : Sym2 (Fin k) → Bool => IsExplicitNBCTree (overlapGraph p) T)
  simpa [nbcRegion] using hq (measurableSet_singleton True)
end HsVirial
