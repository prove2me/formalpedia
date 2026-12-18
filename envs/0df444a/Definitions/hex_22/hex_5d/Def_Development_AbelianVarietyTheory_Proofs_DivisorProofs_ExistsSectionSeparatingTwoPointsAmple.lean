-- Prove2me | Definitions.hex_22.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionSeparatingTwoPointsAmple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionSeparatingTwoPointsAmple
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:21:03.961348+00:00
-- url     : https://prove2.me/theorems/225d94f4-59b2-5e11-823f-dc56a216d55c
-- title:
--   Exists Section Separating Two Points Ample
-- statement:
--   Definitions and structural lemmas for Exists Section Separating Two Points Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionSeparatingTwoPointsAmple.lean

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_ca.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPointInductionKltPairSeparationStatement
import Definitions.hex_e1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingSectionOfIsolatedNonKltPointStatement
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


