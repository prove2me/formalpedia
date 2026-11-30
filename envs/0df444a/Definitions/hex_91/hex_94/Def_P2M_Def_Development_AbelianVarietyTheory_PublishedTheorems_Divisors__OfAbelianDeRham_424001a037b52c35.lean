-- Prove2me | Definitions.hex_91.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__OfAbelianDeRham_424001a037b52c35
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__OfAbelianDeRham_424001a037b52c35
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:30:56.711063+00:00
-- url     : https://prove2.me/theorems/91942076-a0af-55c5-9ea2-1617b4592b1c
-- title:
--   Of Abelian De Rham
-- statement:
--   Definitions and structural lemmas for Of Abelian De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/OfAbelianDeRham.lean

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Published.AbelianDeRhamStructure.Test
variable {R : Type} [CommRing R]
end GlobalTheory.Published.AbelianDeRhamStructure.Test


