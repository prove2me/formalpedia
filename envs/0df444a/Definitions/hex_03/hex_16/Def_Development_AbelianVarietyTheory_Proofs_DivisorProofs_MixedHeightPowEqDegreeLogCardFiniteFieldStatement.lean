-- Prove2me | Definitions.hex_03.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightPowEqDegreeLogCardFiniteFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightPowEqDegreeLogCardFiniteFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:34:40.032314+00:00
-- url     : https://prove2.me/theorems/0316c0c0-bd77-53bf-ad60-97eebac299fd
-- title:
--   Mixed Height Pow Eq Degree Log Card Finite Field Statement
-- statement:
--   Definitions and structural lemmas for Mixed Height Pow Eq Degree Log Card Finite Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedHeightPowEqDegreeLogCardFiniteFieldStatement.lean

import Mathlib
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightPowEqDegreeLogCardFiniteField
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


