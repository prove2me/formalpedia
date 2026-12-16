-- Prove2me | Definitions.hex_6f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDescentSectionsInjectiveEqualizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDescentSectionsInjectiveEqualizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:14:32.692659+00:00
-- url     : https://prove2.me/theorems/6f9908a5-2b10-5393-8999-175e346f5958
-- title:
--   Flat Descent Sections Injective Equalizer
-- statement:
--   Definitions and structural lemmas for Flat Descent Sections Injective Equalizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDescentSectionsInjectiveEqualizer.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveDescentOfAffineOpensStatement
import Definitions.hex_5f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopInjectiveOfSurjectiveIntegralToSpecDomainStatement
import Definitions.hex_13.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeAppTopOfFibreSquareProjectionsEqStatement
import Definitions.hex_20.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveAffineOpenFlatBaseChangeProperStatement
import Definitions.hex_18.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeAppOfFlatBaseChangeEqualisedStatement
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
namespace GlobalTheory
end GlobalTheory


