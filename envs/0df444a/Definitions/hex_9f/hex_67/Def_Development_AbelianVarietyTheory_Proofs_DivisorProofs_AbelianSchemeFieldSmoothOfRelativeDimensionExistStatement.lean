-- Prove2me | Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:58.225657+00:00
-- url     : https://prove2.me/theorems/9f6759f9-9c43-5762-96da-af80d3295e17
-- title:
--   Abelian Scheme Field Smooth Of Relative Dimension Exist Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Field Smooth Of Relative Dimension Exist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeFieldSmoothOfRelativeDimensionExistStatement.lean

import Mathlib
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExist
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


