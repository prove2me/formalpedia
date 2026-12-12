-- Prove2me | Definitions.hex_dd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOnSmallerOpenOfNonvanishingSectio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOnSmallerOpenOfNonvanishingSectio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:26:01.454366+00:00
-- url     : https://prove2.me/theorems/ddef12b7-827f-5605-8af7-417a5c6f6c96
-- title:
--   Exists Generator On Smaller Open Of Nonvanishing Sectio
-- statement:
--   Definitions and structural lemmas for Exists Generator On Smaller Open Of Nonvanishing Sectio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorOnSmallerOpenOfNonvanishingSectio.lean

import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_5c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusPullbackAndVanishIntoLocus
import Definitions.hex_50.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PullSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.GenRestrict
end GlobalTheory.GenRestrict


