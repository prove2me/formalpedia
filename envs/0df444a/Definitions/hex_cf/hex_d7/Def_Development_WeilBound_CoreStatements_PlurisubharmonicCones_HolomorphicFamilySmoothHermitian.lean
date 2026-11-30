-- Prove2me | Definitions.hex_cf.hex_d7.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HolomorphicFamilySmoothHermitian
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_HolomorphicFamilySmoothHermitian
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:47:59.189138+00:00
-- url     : https://prove2.me/theorems/cfd7f91f-6faa-56ba-adb5-1f6d02f7e481
-- title:
--   Holomorphic Family Smooth Hermitian
-- statement:
--   Definitions and structural lemmas for Holomorphic Family Smooth Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HolomorphicFamilySmoothHermitian.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
noncomputable section
namespace LevelTowerAlt.Sg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
def per (R : RiemLat E g Λ) (e : Fin g ⊕ Fin g → Λ) : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ := Matrix.of fun k => R.P (e k)
def frm (f : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (e : Fin g ⊕ Fin g → Λ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
  (2 * Complex.I) • (Int.castRingHom ℂ).mapMatrix (Matrix.of fun k l => f (e k) (e l))
end LevelTowerAlt.Sg


