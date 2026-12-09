-- Prove2me | Definitions.hex_aa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSlowlyIncreasingKilledCapelliPo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSlowlyIncreasingKilledCapelliPo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T20:46:06.156771+00:00
-- url     : https://prove2.me/theorems/aa44b4f8-d071-5299-a3f4-3188c73f5b44
-- title:
--   Finite Dimensional Slowly Increasing Killed Capelli Po
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Slowly Increasing Killed Capelli Po, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSlowlyIncreasingKilledCapelliPo.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothinStatement
import Definitions.hex_63.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameInvariantKilledSmoothSpaceCentreMemStatement
import Definitions.hex_6e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodesStatement
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKilledCapelliSpaceFiniteDimensionalOfFinitenStatement
import Definitions.hex_bb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliKilledSlowlyIncreasingSmoothingMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth Filter Topology
end


