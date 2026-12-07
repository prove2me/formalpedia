-- Prove2me | Definitions.hex_c6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:25:32.833507+00:00
-- url     : https://prove2.me/theorems/c675e1fc-1914-5eed-9977-02619d3220d8
-- title:
--   Bott Chern Form Split Zero
-- statement:
--   Definitions and structural lemmas for Bott Chern Form Split Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZero.lean

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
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
open GlobalTheory.HermFrame Filter Topology
namespace GlobalTheory.BcUnique
end GlobalTheory.BcUnique


