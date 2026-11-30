-- Prove2me | Definitions.hex_26.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageEveryPlace
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageEveryPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:42.013762+00:00
-- url     : https://prove2.me/theorems/2669fbb2-4bc3-54e4-b710-f991435341a3
-- title:
--   Reduction Image Every Place
-- statement:
--   Definitions and structural lemmas for Reduction Image Every Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ReductionImageEveryPlace.lean

import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC
import Definitions.hex_d5.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfBasis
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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
end MassDataIdxSteps


