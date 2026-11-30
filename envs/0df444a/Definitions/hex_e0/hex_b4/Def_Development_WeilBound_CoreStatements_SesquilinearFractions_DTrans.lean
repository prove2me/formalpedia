-- Prove2me | Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:08:09.44804+00:00
-- url     : https://prove2.me/theorems/e0b42e1a-e6d1-5db4-ae48-44e35a72d773
-- title:
--   DTrans
-- statement:
--   Definitions and structural lemmas for DTrans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTrans.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_6c.hex_72.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsNsmulMemSpanFullFamily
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


