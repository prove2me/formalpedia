-- Prove2me | Definitions.hex_b5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumOfDescendedMultiplication
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumOfDescendedMultiplication
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:59:06.659314+00:00
-- url     : https://prove2.me/theorems/b57beef7-7507-59b2-9f7b-ec71726ca0ec
-- title:
--   Exists Descent Datum Of Descended Multiplication
-- statement:
--   Definitions and structural lemmas for Exists Descent Datum Of Descended Multiplication, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentDatumOfDescendedMultiplication.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_c7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumOfDescendedMultiplicationImpor
import Definitions.hex_ea.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearOpenSumMapFlatSurjectiveQuasiCompactStatement
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelPairSumEqOfSumEqOtherPullbackStatement
import Definitions.hex_b8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearOpenEmbeddingCompOfSumMapCompStatement
import Definitions.hex_66.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfSumMapCompFixingNearOpenStatement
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
noncomputable section
namespace GlobalTheory.Mum.Desc
end GlobalTheory.Mum.Desc


