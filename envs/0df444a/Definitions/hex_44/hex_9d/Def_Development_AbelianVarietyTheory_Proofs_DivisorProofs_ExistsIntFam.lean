-- Prove2me | Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFam
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFam
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:16:53.428135+00:00
-- url     : https://prove2.me/theorems/449dcdd7-7607-5d1d-8351-8bc26f9a1aca
-- title:
--   Exists Int Fam
-- statement:
--   Definitions and structural lemmas for Exists Int Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntFam.lean

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
noncomputable section
namespace GlobalTheory.TwBack
variable {R : Type} [CommRing R] [IsDomain R]
end GlobalTheory.TwBack


