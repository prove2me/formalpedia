-- Prove2me | Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftedPolarisationKernelKilledOfUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftedPolarisationKernelKilledOfUnit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:07:31.695272+00:00
-- url     : https://prove2.me/theorems/95d4902f-9ee5-598c-a745-7e0e070cb81f
-- title:
--   Lifted Polarisation Kernel Killed Of Unit
-- statement:
--   Definitions and structural lemmas for Lifted Polarisation Kernel Killed Of Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftedPolarisationKernelKilledOfUnit.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_ab.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedLiftPullbackOneProdEndomorphism
import Definitions.hex_9d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAmpleKer
import Definitions.hex_70.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOfSqZeroAgreePairsStatement
import Definitions.hex_cf.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjEqOneOfPowEqOneOfSqZeroTrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.KerLiftUnit
end GlobalTheory.KerLiftUnit


