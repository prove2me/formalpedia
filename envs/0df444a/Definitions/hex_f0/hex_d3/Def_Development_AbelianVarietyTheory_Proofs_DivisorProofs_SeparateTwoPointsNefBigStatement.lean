-- Prove2me | Definitions.hex_f0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparateTwoPointsNefBigStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparateTwoPointsNefBigStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T04:01:25.347357+00:00
-- url     : https://prove2.me/theorems/f0d32d54-2037-5945-acbe-ce9c9219dce3
-- title:
--   Separate Two Points Nef Big Statement
-- statement:
--   Definitions and structural lemmas for Separate Two Points Nef Big Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparateTwoPointsNefBigStatement.lean

import Mathlib
import Definitions.hex_30.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparateTwoPointsNefBig
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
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


