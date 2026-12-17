-- Prove2me | Definitions.hex_1b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:20:01.361123+00:00
-- url     : https://prove2.me/theorems/1bc383af-52f9-506b-b565-735ab917fd6d
-- title:
--   Exists Local Frames Family
-- statement:
--   Definitions and structural lemmas for Exists Local Frames Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFramesFamily.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MinorDivide
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.VB GlobalTheory.CechPic
open GlobalTheory.TrueGeo.SmallSec (fnMap)
end GlobalTheory.MinorDivide


