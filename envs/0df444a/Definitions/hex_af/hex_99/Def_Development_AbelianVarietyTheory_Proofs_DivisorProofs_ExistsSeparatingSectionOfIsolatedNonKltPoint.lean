-- Prove2me | Definitions.hex_af.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingSectionOfIsolatedNonKltPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingSectionOfIsolatedNonKltPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:29:02.550261+00:00
-- url     : https://prove2.me/theorems/af996c33-b260-5a96-9e9d-5ed300c9b5c0
-- title:
--   Exists Separating Section Of Isolated Non Klt Point
-- statement:
--   Definitions and structural lemmas for Exists Separating Section Of Isolated Non Klt Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingSectionOfIsolatedNonKltPoint.lean

import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_ab.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopologicalKrullDimClosurePointLe
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenInterEqSingletonOfNoGenerisation
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalMultipleAddQWeil
import Definitions.hex_9c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEffQDivAddOfIsQCart
import Definitions.hex_af.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionSeparatingClosedPoint
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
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


