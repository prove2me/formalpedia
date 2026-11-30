-- Prove2me | solution 1 for Gleason.le_sphereInf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:51.602947+00:00
-- url     : https://prove2.me/submissions/28d32af8-aa2b-4348-a378-f0355bb63b48

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_0b.hex_e4.Thm_Gleason_sphere_nonempty

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution {m : ℝ} (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    m ≤ sphereInf f := by
  refine le_csInf sphere_nonempty ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hm u (mem_sphere_zero_iff_norm.mp hu)
end Gleason
