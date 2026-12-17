-- Prove2me | Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchIntegralAdditiveAndDiagonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchIntegralAdditiveAndDiagonalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:04:59.046018+00:00
-- url     : https://prove2.me/theorems/f71ac181-e341-59b7-8a27-a17ed4ad5bc1
-- title:
--   Mixed Arch Integral Additive And Diagonal Statement
-- statement:
--   Definitions and structural lemmas for Mixed Arch Integral Additive And Diagonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedArchIntegralAdditiveAndDiagonalStatement.lean

import Mathlib
import Definitions.hex_73.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchIntegralAdditiveAndDiagonal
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


