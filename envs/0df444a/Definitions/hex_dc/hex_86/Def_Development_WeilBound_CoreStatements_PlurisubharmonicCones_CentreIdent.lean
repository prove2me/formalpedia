-- Prove2me | Definitions.hex_dc.hex_86.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CentreIdent
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_CentreIdent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T09:53:50.177398+00:00
-- url     : https://prove2.me/theorems/dc86a1a3-eb62-5256-92db-0777db9b22e5
-- title:
--   Centre Ident
-- statement:
--   Definitions and structural lemmas for Centre Ident, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/CentreIdent.lean

import Mathlib
import Definitions.hex_2f.hex_a4.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_PhiTransport
import Definitions.hex_0d.hex_63.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TorusExpEqOne
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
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
open GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.QuotLoc GlobalTheory.UU GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {R : Type} [CommRing R] {t : SAB H (Sp R)}
  {g n : ℕ} {M : LieModel t.G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
end LevelTowerAlt.Val


