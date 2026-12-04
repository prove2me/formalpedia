-- Prove2me | Definitions.hex_6a.hex_52.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_LieNormSquareOfFamily
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_LieNormSquareOfFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:19:19.976359+00:00
-- url     : https://prove2.me/theorems/6a523778-fbae-5407-a8d1-aa7dc60882e8
-- title:
--   Lie Norm Square Of Family
-- statement:
--   Definitions and structural lemmas for Lie Norm Square Of Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/LieNormSquareOfFamily.lean

import Definitions.hex_be.hex_ec.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_HermFormSelfEqRe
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
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace PositivityTheory.Xgf
open GlobalTheory.CompanionTheory.Ar.Fl.lie_norm_square_of_family
end PositivityTheory.Xgf


