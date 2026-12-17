-- Prove2me | Definitions.hex_f4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSncAdaptedCoordinatesOfMemNhds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSncAdaptedCoordinatesOfMemNhds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:19:15.08317+00:00
-- url     : https://prove2.me/theorems/f43928cb-5986-526c-ab96-c1027d9d7aac
-- title:
--   Is Snc Adapted Coordinates Of Mem Nhds
-- statement:
--   Definitions and structural lemmas for Is Snc Adapted Coordinates Of Mem Nhds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSncAdaptedCoordinatesOfMemNhds.lean

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
namespace GlobalTheory.PairStep
end GlobalTheory.PairStep


