-- Prove2me | Definitions.hex_2a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantOfGen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantOfGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:44:38.580252+00:00
-- url     : https://prove2.me/theorems/2a49a7d1-4374-5ee2-bf96-f6e5a1102cd4
-- title:
--   Is Dominant Of Gen
-- statement:
--   Definitions and structural lemmas for Is Dominant Of Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantOfGen.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_bf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDominantPullbackWithClass
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option autoImplicit false
namespace GlobalTheory.Desc.PullOpen
open GlobalTheory.Cartier.DomPull
end GlobalTheory.Desc.PullOpen


