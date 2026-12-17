-- Prove2me | Definitions.hex_ac.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratingPairSectionsNormBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratingPairSectionsNormBoundsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:45:31.14979+00:00
-- url     : https://prove2.me/theorems/ac3e1804-430b-547d-92ba-08b941084512
-- title:
--   Generating Pair Sections Norm Bounds Statement
-- statement:
--   Definitions and structural lemmas for Generating Pair Sections Norm Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratingPairSectionsNormBoundsStatement.lean

import Mathlib
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratingPairSectionsNormBounds
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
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


