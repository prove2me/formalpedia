-- Prove2me | solution 1 for Gleason.bddBelow_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:08:20.858489+00:00
-- url     : https://prove2.me/submissions/a789eb5f-652f-476d-894b-b8ff704d3ceb

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution {m : ℝ} (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    BddBelow (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hm u (mem_sphere_zero_iff_norm.mp hu)
end Gleason
