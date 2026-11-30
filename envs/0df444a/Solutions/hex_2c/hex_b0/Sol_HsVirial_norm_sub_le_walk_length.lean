-- Prove2me | solution 1 for HsVirial.norm_sub_le_walk_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:15.524506+00:00
-- url     : https://prove2.me/submissions/a55f4ab2-dd43-4db2-9d2d-2c97c8d3a256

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
theorem _root_.solution {V : Type*} {d : Nat} [Fintype V]
    {G : SimpleGraph V} {position : V → HSPosition d} {u v : V}
    (p : G.Walk u v)
    (hedge : ∀ e ∈ p.edges, hardSphereEdgeDistance position e < (1 : ℝ)) :
    ‖position u - position v‖ ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons u w v hadj p ih =>
    have hhead : hardSphereEdgeDistance position s(u, w) < (1 : ℝ) := by
      exact hedge _ (by simp)
    have htail : ∀ e ∈ p.edges,
        hardSphereEdgeDistance position e < (1 : ℝ) := by
      intro e he
      exact hedge e (by simp [he])
    calc
      ‖position u - position v‖ ≤
          ‖position u - position w‖ + ‖position w - position v‖ := by
        simpa [dist_eq_norm] using
          (dist_triangle (position u) (position w) (position v))
      _ = hardSphereEdgeDistance position s(u, w) +
          ‖position w - position v‖ := by rfl
      _ ≤ 1 + (p.length : ℝ) := by
        gcongr
        exact ih htail
      _ = ((p.cons hadj).length : ℝ) := by simp [add_comm]
end HsVirial
