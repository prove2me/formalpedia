-- Prove2me | Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithSelfIntersectionMonoOfIsNef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithSelfIntersectionMonoOfIsNef
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:39:42.570678+00:00
-- url     : https://prove2.me/theorems/ea31a03a-5199-582c-a2f1-540ae2c3899c
-- title:
--   Arith Self Intersection Mono Of Is Nef
-- statement:
--   Definitions and structural lemmas for Arith Self Intersection Mono Of Is Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithSelfIntersectionMonoOfIsNef.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithKleimanHeightNefOfIsNefStatement
import Definitions.hex_51.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionMonoOfHeightNefStatement
import Definitions.hex_c7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundleIsNefTensStatement
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefPow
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
namespace GlobalTheory.HSNefMono
end GlobalTheory.HSNefMono


