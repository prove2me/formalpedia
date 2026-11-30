-- Prove2me | solution 1 for Gleason.IsFrameFunction.const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:09:09.375069+00:00
-- url     : https://prove2.me/submissions/6482af13-ed0f-4003-a286-a9848d341741

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.coe_orthonormalBasisOfTriple

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f g : EuclideanSpace 𝕜 (Fin n) → ℝ} {W W' : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (c : ℝ) : IsFrameFunction 𝕜 (fun _ : EuclideanSpace 𝕜 (Fin n) => c) (n * c) :=
  fun _ => by simp
end Gleason.IsFrameFunction
