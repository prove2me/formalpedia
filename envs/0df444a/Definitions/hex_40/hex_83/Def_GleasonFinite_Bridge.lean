-- Prove2me | Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
-- name    : GleasonFinite_Bridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:56:10.666095+00:00
-- url     : https://prove2.me/theorems/40833076-cc37-4936-a5b8-fb0e7d009c44
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
set_option autoImplicit false
@[expose] public section
@[expose] public section
open LeanEval.Analysis Module
open scoped ComplexOrder
namespace GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
noncomputable def toMat :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ :=
  (({ LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ ↦ rfl
      map_star' := LinearMap.adjoint_toContinuousLinearMap } :
      (H →ₗ[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)).symm).trans
    (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ H))
theorem isOrthProj_iff (P : H →L[ℂ] H) : IsOrthProj P ↔ IsStarProjection (toMat P) := by
  constructor
  · rintro ⟨hidem, hsa⟩
    exact ⟨hidem.map toMat, hsa.map toMat⟩
  · rintro ⟨hidem, hsa⟩
    have h := toMat.symm_apply_apply P
    exact ⟨h ▸ hidem.map toMat.symm, h ▸ hsa.map toMat.symm⟩
noncomputable def framePackage (f : FrameFunction H) :
    Gleason.ProjectionPackage (finrank ℂ H) where
  p M := f.μ (toMat.symm M)
  nonneg M hM := f.nonneg _ ((isOrthProj_iff _).2 (by rwa [StarAlgEquiv.apply_symm_apply]))
  total_one := by rw [map_one]; exact f.normalized
  additive P Q hP hQ hPQ := by
    rw [map_add]
    refine f.additive _ _ ((isOrthProj_iff _).2 (by rwa [StarAlgEquiv.apply_symm_apply]))
      ((isOrthProj_iff _).2 (by rwa [StarAlgEquiv.apply_symm_apply])) ?_
    rw [← map_mul, hPQ, map_zero]
end GleasonFinite


