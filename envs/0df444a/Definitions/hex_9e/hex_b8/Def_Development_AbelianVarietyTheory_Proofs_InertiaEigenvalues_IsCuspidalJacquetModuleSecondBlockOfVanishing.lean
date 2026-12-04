-- Prove2me | Definitions.hex_9e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalJacquetModuleSecondBlockOfVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalJacquetModuleSecondBlockOfVanishing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:00:31.311521+00:00
-- url     : https://prove2.me/theorems/9eb8a1e4-4902-5a61-a00d-925f084f001d
-- title:
--   Is Cuspidal Jacquet Module Second Block Of Vanishing
-- statement:
--   Definitions and structural lemmas for Is Cuspidal Jacquet Module Second Block Of Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalJacquetModuleSecondBlockOfVanishing.lean

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfJacquetMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
namespace GlobalTheory.JacMinCuspGL
open GlobalTheory.SmGL.CuspMax GlobalTheory.JacMinCusp Matrix
end GlobalTheory.JacMinCuspGL


