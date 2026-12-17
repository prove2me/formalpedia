-- Prove2me | Definitions.hex_fa.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalArchIntegralChernPowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalArchIntegralChernPowerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:01:17.444606+00:00
-- url     : https://prove2.me/theorems/fa6eec18-345b-5f3c-b31e-80485d53ecff
-- title:
--   Exists Linear Functional Arch Integral Chern Power Statement
-- statement:
--   Definitions and structural lemmas for Exists Linear Functional Arch Integral Chern Power Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFunctionalArchIntegralChernPowerStatement.lean

import Mathlib
import Definitions.hex_4a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalArchIntegralChernPower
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


