-- Prove2me | Definitions.hex_3b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:56:27.509343+00:00
-- url     : https://prove2.me/theorems/3b0a605e-1abd-5868-b2d7-c32992a5679f
-- title:
--   Bott Chern Form Pullback Statement
-- statement:
--   Definitions and structural lemmas for Bott Chern Form Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormPullbackStatement.lean

import Mathlib
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormPullback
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


