-- Prove2me | Definitions.hex_fe.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAVecVMulVec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAVecVMulVec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:39:09.886363+00:00
-- url     : https://prove2.me/theorems/feeca7df-f821-561e-82a4-c3b8e1ee46e0
-- title:
--   Im AVec VMul Vec
-- statement:
--   Definitions and structural lemmas for Im AVec VMul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAVecVMulVec.lean

import Definitions.hex_94.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfLocalMod
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
end MassDataIdxSteps


