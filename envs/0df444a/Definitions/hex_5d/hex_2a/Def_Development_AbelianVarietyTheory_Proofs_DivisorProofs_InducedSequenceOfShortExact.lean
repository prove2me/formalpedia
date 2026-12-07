-- Prove2me | Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSequenceOfShortExact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSequenceOfShortExact
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:25:33.815008+00:00
-- url     : https://prove2.me/theorems/5d2a7ff3-23c6-5e0c-8c38-59dd041f7380
-- title:
--   Induced Sequence Of Short Exact
-- statement:
--   Definitions and structural lemmas for Induced Sequence Of Short Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSequenceOfShortExact.lean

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
namespace GlobalTheory.BcUnique
end GlobalTheory.BcUnique


