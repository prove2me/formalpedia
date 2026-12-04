-- Prove2me | Definitions.hex_87.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotLcAtAddOfIsNkltCentre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotLcAtAddOfIsNkltCentre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T19:22:40.777473+00:00
-- url     : https://prove2.me/theorems/87f0e8ad-6014-50d4-8de5-b54e605bed9e
-- title:
--   Not Lc At Add Of Is Nklt Centre
-- statement:
--   Definitions and structural lemmas for Not Lc At Add Of Is Nklt Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotLcAtAddOfIsNkltCentre.lean

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalLocalEquationAddSmulDivisorStatement
import Definitions.hex_f2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataLogTerminalLogCanonicalGenerisationStatement
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCanonicalAtIffOfIsLogCanonicalLocalEquationStatement
import Definitions.hex_11.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalEquationEffectiveQCartierDivisorStatement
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


