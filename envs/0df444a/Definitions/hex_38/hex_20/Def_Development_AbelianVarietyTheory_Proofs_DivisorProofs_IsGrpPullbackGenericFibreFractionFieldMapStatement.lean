-- Prove2me | Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenericFibreFractionFieldMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenericFibreFractionFieldMapStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:00:37.499369+00:00
-- url     : https://prove2.me/theorems/3820f59b-b023-56c8-95f7-c5a95db385c3
-- title:
--   Is Grp Pullback Generic Fibre Fraction Field Map Statement
-- statement:
--   Definitions and structural lemmas for Is Grp Pullback Generic Fibre Fraction Field Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackGenericFibreFractionFieldMapStatement.lean

import Mathlib
import Definitions.hex_91.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenericFibreFractionFieldMap
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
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
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc


