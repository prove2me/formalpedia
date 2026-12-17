-- Prove2me | Definitions.hex_5b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaChernClassBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaChernClassBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:23.547514+00:00
-- url     : https://prove2.me/theorems/5b673eea-b49b-5010-afb0-ff0937350c38
-- title:
--   Theta Chern Class Base Change
-- statement:
--   Definitions and structural lemmas for Theta Chern Class Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaChernClassBaseChange.lean

import Mathlib
import Definitions.hex_42.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverOverIntegersExistsStatement
import Definitions.hex_39.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverPullbackThetaDegreeStatement
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantAbelianSchemeThetaDegreeZeroStatement
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductPolarizedThetaDegreeAdditiveStatement
import Definitions.hex_82.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticCurveThetaStatement
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField


