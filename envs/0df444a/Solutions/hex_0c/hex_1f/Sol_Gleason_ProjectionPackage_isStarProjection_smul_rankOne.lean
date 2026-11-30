-- Prove2me | solution 1 for Gleason.ProjectionPackage.isStarProjection_smul_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:04:57.904796+00:00
-- url     : https://prove2.me/submissions/eb451f7a-5356-4c15-baaa-18b4468eb059

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_6b.hex_92.Thm_Gleason_isStarProjection_rankOne
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {l : ℝ} (hl : l = 0 ∨ l = 1)
    {b : EuclideanSpace ℂ (Fin N)} (hb : ‖b‖ = 1) : IsStarProjection (l • rankOne b) := by
  rcases hl with rfl | rfl
  · simp
  · simpa using isStarProjection_rankOne hb
end Gleason.ProjectionPackage
