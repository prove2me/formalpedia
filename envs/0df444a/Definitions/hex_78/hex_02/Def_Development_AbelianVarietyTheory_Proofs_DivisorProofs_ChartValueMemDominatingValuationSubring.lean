-- Prove2me | Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueMemDominatingValuationSubring
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueMemDominatingValuationSubring
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:05:02.236451+00:00
-- url     : https://prove2.me/theorems/78026434-3c8f-5d55-99b7-7c390b4c47be
-- title:
--   Chart Value Mem Dominating Valuation Subring
-- statement:
--   Definitions and structural lemmas for Chart Value Mem Dominating Valuation Subring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartValueMemDominatingValuationSubring.lean

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageGenericBaseChangeModificatio
import Definitions.hex_89.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedDominatingDvrClosedFibrePointIsTraitStatement
import Definitions.hex_0b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueMemRangeOfAgreeTraitExtensionStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


