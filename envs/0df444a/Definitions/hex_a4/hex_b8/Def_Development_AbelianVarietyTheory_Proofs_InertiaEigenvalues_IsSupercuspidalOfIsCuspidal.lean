-- Prove2me | Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:59:30.291898+00:00
-- url     : https://prove2.me/theorems/a4b82297-1e2c-5ed8-bc0f-1ab348090cd4
-- title:
--   Is Supercuspidal Of Is Cuspidal
-- statement:
--   Definitions and structural lemmas for Is Supercuspidal Of Is Cuspidal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
namespace GlobalTheory.CuspCoef
section Lemmas
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Lemmas
end GlobalTheory.CuspCoef


