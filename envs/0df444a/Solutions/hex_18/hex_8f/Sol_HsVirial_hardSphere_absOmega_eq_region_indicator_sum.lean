-- Prove2me | solution 1 for HsVirial.hardSphere_absOmega_eq_region_indicator_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:31.512476+00:00
-- url     : https://prove2.me/submissions/96f7f62f-2857-430a-ab62-eeabfc5f4123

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
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_80.hex_99.Thm_HsVirial_hardSphereMayerKernel_zero_of_not_connected
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_3f.hex_e0.Thm_HsVirial_m_eq_signed_NBC_of_connected
import Theorems.hex_34.hex_f4.Thm_HsVirial_mayerKernel_eq_m
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_a4.hex_3c.Thm_HsVirial_nbc_tree_decomposition_region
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
theorem _root_.solution
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) :
    |hardSphereOmega r| =
      ∑ T ∈ treeUniverse (V := Fin k),
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := d)) T).indicator
          (fun _ : HardSphereConfiguration k d => (1 : ℝ)) r := by
  by_cases hG : (overlapGraph (hardSphereActiveExact r)).Connected
  · have hkernel : mayerKernel (hardSphereActiveExact r) =
        (-1 : Int) ^ (Fintype.card (Fin k) - 1) *
          (NBC (overlapGraph (hardSphereActiveExact r)) : Int) := by
      rw [mayerKernel_eq_m]
      exact m_eq_signed_NBC_of_connected hG
    have hdecomp := nbc_tree_decomposition_region
      (V := Fin k) (hardSphereActiveExact (k := k) (d := d)) r
    rw [if_pos hG] at hdecomp
    have hdecompR := congrArg (fun n : Nat => (n : ℝ)) hdecomp
    simpa [hardSphereOmega, hkernel, Set.indicator, Int.cast_mul,
      Int.cast_pow] using hdecompR
  · have hzero := hardSphereMayerKernel_zero_of_not_connected r hG
    have hdecomp := nbc_tree_decomposition_region
      (V := Fin k) (hardSphereActiveExact (k := k) (d := d)) r
    rw [if_neg hG] at hdecomp
    have hdecompR := congrArg (fun n : Nat => (n : ℝ)) hdecomp
    simpa [hardSphereOmega, hzero, Set.indicator] using hdecompR
end HsVirial
