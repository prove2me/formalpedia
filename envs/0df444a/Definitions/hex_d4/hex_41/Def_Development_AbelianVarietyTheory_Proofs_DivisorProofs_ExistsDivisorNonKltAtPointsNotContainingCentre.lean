-- Prove2me | Definitions.hex_d4.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorNonKltAtPointsNotContainingCentre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorNonKltAtPointsNotContainingCentre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:55:43.387003+00:00
-- url     : https://prove2.me/theorems/d44105fc-14e0-53a4-bfa5-b883bf192bfa
-- title:
--   Exists Divisor Non Klt At Points Not Containing Centre
-- statement:
--   Definitions and structural lemmas for Exists Divisor Non Klt At Points Not Containing Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDivisorNonKltAtPointsNotContainingCentre.lean

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_40.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilQDivisorAvoidsPointCartierIffNotMemSupp
import Definitions.hex_7b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffQCartierNumEquivMultipleNonnegSmul
import Definitions.hex_f8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalConst
import Definitions.hex_20.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSectionAngehrnSiuInductiveStepStatement
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
namespace GlobalTheory.PairStep
end GlobalTheory.PairStep


