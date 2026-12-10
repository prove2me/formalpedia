-- Prove2me | Definitions.hex_0d.hex_63.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TorusExpEqOne
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_TorusExpEqOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T08:34:05.361693+00:00
-- url     : https://prove2.me/theorems/0d63476e-feb2-5087-8df6-447c2da1c02a
-- title:
--   Torus Exp Eq One
-- statement:
--   Definitions and structural lemmas for Torus Exp Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TorusExpEqOne.lean

import Mathlib
import Definitions.hex_ca.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalNearBoundary
import Definitions.hex_48.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixMiddle
import Definitions.hex_3b.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixRight
import Definitions.hex_ef.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeSpans
import Definitions.hex_e5.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeDiscreteFreeStatement
import Definitions.hex_57.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExponentialSurjectiveSemiabelian
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace LevelTowerAlt.Val
open GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PerSpan GlobalTheory.CompanionTheory.Ar.QuotLoc GlobalTheory.CompanionTheory.Ar.QuotLoc.Lat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {R : Type} [CommRing R] {t : SAB H (Sp R)}
  {g n : ℕ} {M : LieModel t.G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
end LevelTowerAlt.Val


