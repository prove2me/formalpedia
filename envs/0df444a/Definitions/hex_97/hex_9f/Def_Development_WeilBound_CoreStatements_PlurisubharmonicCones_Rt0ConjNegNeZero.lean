-- Prove2me | Definitions.hex_97.hex_9f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_Rt0ConjNegNeZero
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_Rt0ConjNegNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:49.710713+00:00
-- url     : https://prove2.me/theorems/979fec74-5741-5645-9f7e-affb47e2eb19
-- title:
--   Rt0 Conj Neg Ne Zero
-- statement:
--   Definitions and structural lemmas for Rt0 Conj Neg Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/Rt0ConjNegNeZero.lean

import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LogOmBound
import Definitions.hex_36.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FlatSat
import Definitions.hex_28.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieSignatureNumberField
import Definitions.hex_bb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyUniformisationStatement
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfResolutionGagaStatement
import Definitions.hex_8e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormulaStatement
import Definitions.hex_7a.hex_eb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GroundTheory.Heights₂.Heights
namespace LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end LevelTowerAlt


