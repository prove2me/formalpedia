-- Prove2me | Definitions.hex_bc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixedHeightByInductionSuccStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixedHeightByInductionSuccStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:37:18.731658+00:00
-- url     : https://prove2.me/theorems/bc9e4968-90f9-5ce6-aa71-6e8c3cf38057
-- title:
--   Is Mixed Height By Induction Succ Statement
-- statement:
--   Definitions and structural lemmas for Is Mixed Height By Induction Succ Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMixedHeightByInductionSuccStatement.lean

import Mathlib
import Definitions.hex_3b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixedHeightByInductionSucc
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


