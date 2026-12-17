-- Prove2me | Definitions.hex_64.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightRecursiveValueWellDefinedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightRecursiveValueWellDefinedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:43:44.792183+00:00
-- url     : https://prove2.me/theorems/649b516b-bd9a-5103-8ed4-574ef909da84
-- title:
--   Mixed Height Recursive Value Well Defined Statement
-- statement:
--   Definitions and structural lemmas for Mixed Height Recursive Value Well Defined Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedHeightRecursiveValueWellDefinedStatement.lean

import Mathlib
import Definitions.hex_82.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightRecursiveValueWellDefined
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt


