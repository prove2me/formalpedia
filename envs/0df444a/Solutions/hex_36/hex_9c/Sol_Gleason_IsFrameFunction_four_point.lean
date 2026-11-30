-- Prove2me | solution 1 for Gleason.IsFrameFunction.four_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:00:09.195264+00:00
-- url     : https://prove2.me/submissions/38079f14-7638-44f6-bb41-da6442482b44

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff
public import Theorems.hex_a3.hex_9b.Thm_Gleason_IsFrameFunction_eq_of_triple

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {w s t s' t' : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hs' : ‖s'‖ = 1) (ht' : ‖t'‖ = 1)
    (hsw : ⟪s, w⟫_ℝ = 0) (htw : ⟪t, w⟫_ℝ = 0) (hs'w : ⟪s', w⟫_ℝ = 0) (ht'w : ⟪t', w⟫_ℝ = 0)
    (hst : ⟪s, t⟫_ℝ = 0) (hs't' : ⟪s', t'⟫_ℝ = 0) : f s + f t = f s' + f t' := by
  have h1 := hf.eq_of_triple (orthonormal_triple_iff.mpr ⟨hs, ht, hw, hst, hsw, htw⟩)
  have h2 := hf.eq_of_triple (orthonormal_triple_iff.mpr ⟨hs', ht', hw, hs't', hs'w, ht'w⟩)
  linarith
end Gleason.IsFrameFunction
