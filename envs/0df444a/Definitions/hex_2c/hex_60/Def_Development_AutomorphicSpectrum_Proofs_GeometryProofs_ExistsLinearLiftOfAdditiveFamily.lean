-- Prove2me | Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:14:07.758989+00:00
-- url     : https://prove2.me/theorems/2c60615e-baad-5338-9f70-9955e6696b5c
-- title:
--   Exists Linear Lift Of Additive Family
-- statement:
--   Definitions and structural lemmas for Exists Linear Lift Of Additive Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
section Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
end Analysis
section Scheme
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g n : ℕ}
  {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
end Scheme
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
namespace GlobalTheory.CompanionTheory.Ar.Flat
end GlobalTheory.CompanionTheory.Ar.Flat


