-- Prove2me | Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPointInductionKltPairSeparation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPointInductionKltPairSeparation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:52:39.615998+00:00
-- url     : https://prove2.me/theorems/8d1fc648-4cae-5ffe-8e9a-3357a5ddd536
-- title:
--   Two Point Induction Klt Pair Separation
-- statement:
--   Definitions and structural lemmas for Two Point Induction Klt Pair Separation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPointInductionKltPairSeparation.lean

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_9f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QWeilZeroCartier
import Definitions.hex_95.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopologicalKrullDimClosurePointLeStatement
import Definitions.hex_9b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPointInductionStepLogCanonicalStatement
import Definitions.hex_74.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LcCutTwoClosedPointsOneCentreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
namespace GlobalTheory.PairStep
end GlobalTheory.PairStep
namespace GlobalTheory.PairStep
end GlobalTheory.PairStep


