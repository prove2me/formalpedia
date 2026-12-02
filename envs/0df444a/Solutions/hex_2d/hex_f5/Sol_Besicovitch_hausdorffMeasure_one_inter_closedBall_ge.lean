-- Prove2me | solution 1 for Besicovitch.hausdorffMeasure_one_inter_closedBall_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:23.151278+00:00
-- url     : https://prove2.me/submissions/afd2fa96-316f-4541-a79a-731415d2be05

module
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Definitions.hex_2a.hex_4f.Def_Besicovitch_Rectifiability_FiniteContinuum
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty


section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
@[simp]
private theorem polygonalChain_nil (x : E) :
    polygonalChain x [] = fun _ ↦ x := rfl
@[simp]
private theorem polygonalChain_zero (x : E)
    (l : List E) :
    polygonalChain x l 0 = x := by
  cases l <;> simp [polygonalChain]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace E] [BorelSpace E]
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {s : Set X} (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {r : ℝ} (hry : r ≤ dist x y) :
    ENNReal.ofReal r ≤ μH[1] (s ∩ Metric.closedBall x r) := by
  let f : X → ℝ := fun z ↦ dist x z
  have hf : LipschitzWith 1 f := LipschitzWith.dist_right x
  have hfull : Icc 0 (dist x y) ⊆ f '' s := by
    simpa [f] using hs.intermediate_value hx hy hf.continuous.continuousOn
  have hIcc : Icc 0 r ⊆ f '' (s ∩ Metric.closedBall x r) := by
    intro t ht
    have ht' : t ∈ Icc 0 (dist x y) := ⟨ht.1, ht.2.trans hry⟩
    obtain ⟨z, hz, hzt⟩ := hfull ht'
    refine ⟨z, ⟨hz, ?_⟩, hzt⟩
    rw [Metric.mem_closedBall]
    calc
      dist z x = f z := by simp [f, dist_comm]
      _ = t := hzt
      _ ≤ r := ht.2
  calc
    ENNReal.ofReal r = μH[1] (Icc 0 r) := by
      rw [hausdorffMeasure_real, Real.volume_Icc]
      simp
    _ ≤ μH[1] (f '' (s ∩ Metric.closedBall x r)) := measure_mono hIcc
    _ ≤ μH[1] (s ∩ Metric.closedBall x r) := by
      simpa using hf.hausdorffMeasure_image_le (d := 1) zero_le_one
        (s ∩ Metric.closedBall x r)
end Besicovitch
