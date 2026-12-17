-- Prove2me | Definitions.hex_b4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirationalPrimeDivisorOrdersFunctionsTopForms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirationalPrimeDivisorOrdersFunctionsTopForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:59:24.325846+00:00
-- url     : https://prove2.me/theorems/b4989d0f-791f-50a4-9780-292eac02756a
-- title:
--   Birational Prime Divisor Orders Functions Top Forms
-- statement:
--   Definitions and structural lemmas for Birational Prime Divisor Orders Functions Top Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BirationalPrimeDivisorOrdersFunctionsTopForms.lean

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_e5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentialsStatement
import Definitions.hex_0f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffectiveCartierDivisorPullbackOfDominant
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_34.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdFunctionFieldPullbackPrimeDivisorOver
import Definitions.hex_3c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrderBirationalPullback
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
open GlobalTheory.Discrepancy GlobalTheory.EtaleKlt
set_option autoImplicit false
namespace GlobalTheory.BirOrd
end GlobalTheory.BirOrd


