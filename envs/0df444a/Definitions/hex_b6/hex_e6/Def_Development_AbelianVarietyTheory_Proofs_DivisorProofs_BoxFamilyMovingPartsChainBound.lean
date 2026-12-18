-- Prove2me | Definitions.hex_b6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyMovingPartsChainBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyMovingPartsChainBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:46:43.10889+00:00
-- url     : https://prove2.me/theorems/b6e618e2-2693-51b3-b3b1-965eec402fba
-- title:
--   Box Family Moving Parts Chain Bound
-- statement:
--   Definitions and structural lemmas for Box Family Moving Parts Chain Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxFamilyMovingPartsChainBound.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_03.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLineBundleIsNefShiftOfNonneg
import Definitions.hex_9e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFubiniStudyOfTotallyOrderedRatFnFamilyStatement
import Definitions.hex_fc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyBundleIsNefOfNonnegWeightsStatement
import Definitions.hex_63.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeFubiniStudyBoxFamilyStatement
import Definitions.hex_31.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudySubfamilyLeShiftFubiniStudyFamilyStatement
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithKleimanHeightNefOfIsNefStatement
import Definitions.hex_7f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithSelfIntersectionMonoOfIsNefStatement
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
namespace GlobalTheory.HSNef
end GlobalTheory.HSNef


