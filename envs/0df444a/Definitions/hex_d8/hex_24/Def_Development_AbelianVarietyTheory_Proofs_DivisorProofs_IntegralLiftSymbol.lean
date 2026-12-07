-- Prove2me | Definitions.hex_d8.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLiftSymbol
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLiftSymbol
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T18:49:48.312627+00:00
-- url     : https://prove2.me/theorems/d8245b6d-fa71-5b7b-9fb4-26f23a6e3e5f
-- title:
--   Integral Lift Symbol
-- statement:
--   Definitions and structural lemmas for Integral Lift Symbol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralLiftSymbol.lean

import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Mathlib
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
set_option autoImplicit false
namespace GlobalTheory.HSCore.IntLift
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.HSCore.IntLift
namespace GlobalTheory.HSCore
end GlobalTheory.HSCore


