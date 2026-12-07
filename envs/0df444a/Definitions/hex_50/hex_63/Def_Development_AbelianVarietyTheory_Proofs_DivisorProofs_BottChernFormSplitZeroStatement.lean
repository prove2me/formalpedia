-- Prove2me | Definitions.hex_50.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZeroStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:27:33.952085+00:00
-- url     : https://prove2.me/theorems/506312ff-aebc-5ca2-b63e-685adf23e0b9
-- title:
--   Bott Chern Form Split Zero Statement
-- statement:
--   Definitions and structural lemmas for Bott Chern Form Split Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZeroStatement.lean

import Mathlib
import Definitions.hex_c6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZero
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


