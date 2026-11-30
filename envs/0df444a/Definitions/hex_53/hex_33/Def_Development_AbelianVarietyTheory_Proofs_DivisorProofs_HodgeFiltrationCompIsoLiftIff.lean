-- Prove2me | Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationCompIsoLiftIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationCompIsoLiftIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:19.666195+00:00
-- url     : https://prove2.me/theorems/53334b61-9f95-54f5-9635-be90f5d15128
-- title:
--   Hodge Filtration Comp Iso Lift Iff
-- statement:
--   Definitions and structural lemmas for Hodge Filtration Comp Iso Lift Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationCompIsoLiftIff.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SqLift
end GlobalTheory.SqLift


