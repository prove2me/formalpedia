-- Prove2me | Definitions.hex_4e.hex_98.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTransUnit
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_DTransUnit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:05.815942+00:00
-- url     : https://prove2.me/theorems/4e98ca04-8e9e-52b1-ba92-66e319cc24b6
-- title:
--   DTrans Unit
-- statement:
--   Definitions and structural lemmas for DTrans Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTransUnit.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_ac.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqUnimodularDualStatement
import Definitions.hex_24.hex_95.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLeStatement
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace PositivityTheory.Xgf
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
end
end PositivityTheory.Xgf


