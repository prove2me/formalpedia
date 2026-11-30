-- Prove2me | Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
-- name    : GleasonFinite_Gleason_Sphere
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:47:41.112495+00:00
-- url     : https://prove2.me/theorems/9d5450c6-93c4-46fd-9786-82f20b4b07f8
-- title:
--   Sphere
-- statement:
--   Definitions and structural lemmas for Sphere, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped Matrix InnerProductSpace
namespace Gleason
def cross (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (⇑x ⨯₃ ⇑y)
@[simp] lemma coe_cross (x y : EuclideanSpace ℝ (Fin 3)) : ⇑(cross x y) = ⇑x ⨯₃ ⇑y := rfl
noncomputable def orthonormalBasisOfTriple {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : Orthonormal ℝ v) : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk hv (by
    have h := (basisOfOrthonormalOfCardEqFinrank hv (by simp)).span_eq
    rw [coe_basisOfOrthonormalOfCardEqFinrank] at h
    exact h.ge)
namespace IsFrameFunction
section Linear
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f g : EuclideanSpace 𝕜 (Fin n) → ℝ} {W W' : ℝ}
end Linear
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
end IsFrameFunction
noncomputable def sphereSup (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  sSup (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
noncomputable def sphereInf (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  sInf (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
section SupInf
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
end SupInf
end Gleason
end


