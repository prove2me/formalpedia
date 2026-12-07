-- Prove2me | Definitions.hex_b8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibr
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:38:14.212204+00:00
-- url     : https://prove2.me/theorems/b8dc0188-3c0a-5aea-aee8-45eddab2e301
-- title:
--   Curve Degree Nonneg Zmod Fibre Of Nef On Finite Field Fibr
-- statement:
--   Definitions and structural lemmas for Curve Degree Nonneg Zmod Fibre Of Nef On Finite Field Fibr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibr.lean

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)
namespace GlobalTheory.NefFibPrime
end GlobalTheory.NefFibPrime


