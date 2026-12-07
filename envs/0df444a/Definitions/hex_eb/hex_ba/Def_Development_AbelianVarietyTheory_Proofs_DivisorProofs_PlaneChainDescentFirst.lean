-- Prove2me | Definitions.hex_eb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneChainDescentFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneChainDescentFirst
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:34:01.317702+00:00
-- url     : https://prove2.me/theorems/ebba1ddb-f1c0-5c30-abcd-4ef5276785cb
-- title:
--   Plane Chain Descent First
-- statement:
--   Definitions and structural lemmas for Plane Chain Descent First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneChainDescentFirst.lean

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_17.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumUniquenessOnSimplyConnectedStatement
import Definitions.hex_70.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTwistByCharacterStatement
import Definitions.hex_37.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIndexPreservedByActionStatement
import Definitions.hex_50.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTransformUnderSymplecticStatement
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumTransformUnderUnipotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RatInv
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
end GlobalTheory.RatInv


