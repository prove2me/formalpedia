-- Prove2me | Definitions.hex_d1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearOpenSumMapFlatSurjectiveQuasiCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearOpenSumMapFlatSurjectiveQuasiCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:12:15.143361+00:00
-- url     : https://prove2.me/theorems/d1536268-0c86-5a48-a035-7c372795ed1e
-- title:
--   Near Open Sum Map Flat Surjective Quasi Compact
-- statement:
--   Definitions and structural lemmas for Near Open Sum Map Flat Surjective Quasi Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NearOpenSumMapFlatSurjectiveQuasiCompact.lean

import Mathlib
import Definitions.hex_c7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumOfDescendedMultiplicationImpor
import Definitions.hex_29.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceOfSmoothFieldOfConnectedSpace
import Definitions.hex_d0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOpenPartGroupSchemeProductMapStatement
import Definitions.hex_84.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOpenPartProductMapIrreducibleFibresStatement
import Definitions.hex_d0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearOpenPullbackToSelfProductSurjectiveStatement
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
namespace GlobalTheory.Mum.Desc
end GlobalTheory.Mum.Desc


