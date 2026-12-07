-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.zero_exponent_gives_constant_paths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:19:23.698372+00:00
-- url     : https://prove2.me/submissions/7190a50c-4323-43ed-a70f-76493fa41cd9

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_a3.hex_90.Thm_Kyprianou_Ch10_Bridges_zero_exponent_fixes_each_coordinate
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (h0 : ∀ θ : Time, Mechanism.psi T θ = 0)
    (x : ℝ) : ∀ᵐ w ∂X.law x, ∀ t : Time, X.path t w = x := by
  have hR (q : ℚ) : ∀ᵐ w ∂X.law x, X.path (Real.toNNReal (q : ℝ)) w = x :=
    Kyprianou.Ch10.Bridges.zero_exponent_fixes_each_coordinate X T hL h0 x _
  filter_upwards [ae_all_iff.mpr hR] with w hw
  intro t
  by_contra h
  have hN := (hX.1 w t).eventually (isClosed_singleton.isOpen_compl.mem_nhds
    (show X.path t w ∈ ({x} : Set ℝ)ᶜ from h))
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hN
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + d by linarith)
  let r : Time := Real.toNNReal (q : ℝ)
  have hrR : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
  have htr : t ≤ r := by rw [← NNReal.coe_le_coe,hrR]; exact hq.le
  have hD : r ∈ Metric.ball t d := by
    rw [Metric.mem_ball,NNReal.dist_eq,hrR,abs_of_nonneg (sub_nonneg.mpr hq.le)]
    linarith
  exact hBall ⟨hD,htr⟩ (hw q)
