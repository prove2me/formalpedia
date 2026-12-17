-- Prove2me | Definitions.hex_0c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosPullOfGenericallySmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosPullOfGenericallySmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:38:31.805799+00:00
-- url     : https://prove2.me/theorems/0c4bdb3a-c5c3-5f2a-9752-cf0fd0f74a67
-- title:
--   Semi Pos Pull Of Generically Smooth
-- statement:
--   Definitions and structural lemmas for Semi Pos Pull Of Generically Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiPosPullOfGenericallySmooth.lean

import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_e8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosRegPull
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HermLB
open Set GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic
open ReciprocityTheory.L2DbarEstimates (V leviV)
end GlobalTheory.HermLB


