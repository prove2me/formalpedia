-- Prove2me | solution 1 for Gleason.le_sphereSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:13:33.054678+00:00
-- url     : https://prove2.me/submissions/dec81c0f-665b-4d92-aaba-30f5ce402c2c

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_67.hex_94.Thm_Gleason_bddAbove_sphere

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution {M : ℝ} (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : f s ≤ sphereSup f :=
  le_csSup (bddAbove_sphere hM) ⟨s, mem_sphere_zero_iff_norm.mpr hs, rfl⟩
end Gleason
