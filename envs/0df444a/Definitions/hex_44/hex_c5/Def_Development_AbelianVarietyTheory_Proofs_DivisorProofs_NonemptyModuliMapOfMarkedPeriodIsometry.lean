-- Prove2me | Definitions.hex_44.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliMapOfMarkedPeriodIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliMapOfMarkedPeriodIsometry
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:06.172472+00:00
-- url     : https://prove2.me/theorems/44c55aed-e7c3-55ec-8e1b-ddede6e5e87c
-- title:
--   Nonempty Moduli Map Of Marked Period Isometry
-- statement:
--   Definitions and structural lemmas for Nonempty Moduli Map Of Marked Period Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyModuliMapOfMarkedPeriodIsometry.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedBundleIsoOfWeilPairingEqStatement
import Definitions.hex_81.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsMonHomOfLinearMapKernelsStatement
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_b6.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullGenLBIsGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
namespace GlobalTheory.HTIso
end GlobalTheory.HTIso


