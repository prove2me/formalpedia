-- Prove2me | Definitions.hex_47.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedWeilDivisorSumSymmNoCommonDivisorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedWeilDivisorSumSymmNoCommonDivisorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:31:05.526877+00:00
-- url     : https://prove2.me/theorems/47c2ae32-2746-546a-a7fe-e7a9191f7507
-- title:
--   Iterated Weil Divisor Sum Symm No Common Divisor Statement
-- statement:
--   Definitions and structural lemmas for Iterated Weil Divisor Sum Symm No Common Divisor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedWeilDivisorSumSymmNoCommonDivisorStatement.lean

import Mathlib
import Definitions.hex_be.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedWeilDivisorSumSymmNoCommonDivisor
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


