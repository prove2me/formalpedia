-- Prove2me | Definitions.hex_78.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBottChernFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBottChernFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:19:01.130697+00:00
-- url     : https://prove2.me/theorems/78a21cfa-3c5c-5844-bcc9-8bdc2e2f7f26
-- title:
--   Ddc Bott Chern Form Statement
-- statement:
--   Definitions and structural lemmas for Ddc Bott Chern Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBottChernFormStatement.lean

import Mathlib
import Definitions.hex_72.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBottChernForm
import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder


