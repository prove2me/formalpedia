-- Prove2me | Definitions.hex_14.hex_5c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_TraceIntegralOfCodifferent
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_TraceIntegralOfCodifferent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:20.127301+00:00
-- url     : https://prove2.me/theorems/145c090e-69bc-5297-859f-68d918aed7e4
-- title:
--   Trace Integral Of Codifferent
-- statement:
--   Definitions and structural lemmas for Trace Integral Of Codifferent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/TraceIntegralOfCodifferent.lean

import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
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
namespace GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CompanionTheory.Ar.Fl
namespace PositivityTheory.Xgf
end PositivityTheory.Xgf


