-- Prove2me | Definitions.hex_9a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeDivisorOverTargetOfBirational
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeDivisorOverTargetOfBirational
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:52.059386+00:00
-- url     : https://prove2.me/theorems/9aae1a1d-31b7-510e-b376-1d26e04d1146
-- title:
--   Exists Prime Divisor Over Target Of Birational
-- statement:
--   Definitions and structural lemmas for Exists Prime Divisor Over Target Of Birational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeDivisorOverTargetOfBirational.lean

import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_e5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentialsStatement
import Definitions.hex_0f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffectiveCartierDivisorPullbackOfDominant
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_ff.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeDivisorOverTargetBirational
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
noncomputable section
namespace GlobalTheory.Discrepancy
end GlobalTheory.Discrepancy


