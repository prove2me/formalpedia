-- Prove2me | Definitions.hex_3d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightNonnegVerticalOfNefOnFibres
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightNonnegVerticalOfNefOnFibres
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:29:29.120496+00:00
-- url     : https://prove2.me/theorems/3d96f757-9d62-5d86-b3f4-fdbf1fa26953
-- title:
--   Arith Height Nonneg Vertical Of Nef On Fibres
-- statement:
--   Definitions and structural lemmas for Arith Height Nonneg Vertical Of Nef On Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHeightNonnegVerticalOfNefOnFibres.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIntersectionNumberNonnegSubscheme
import Definitions.hex_01.hex_c6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_NefLineBundleNumericalTheoremsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
namespace GlobalTheory.VertHeight
end GlobalTheory.VertHeight


