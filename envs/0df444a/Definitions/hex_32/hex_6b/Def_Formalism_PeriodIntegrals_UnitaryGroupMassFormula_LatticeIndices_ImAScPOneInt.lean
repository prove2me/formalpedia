-- Prove2me | Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:54:01.945792+00:00
-- url     : https://prove2.me/theorems/326bed6a-335f-5127-a493-2b32030da1d7
-- title:
--   Im ASc POne Int
-- statement:
--   Definitions and structural lemmas for Im ASc POne Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAScPOneInt.lean

import Definitions.hex_3e.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAPsiVScPSame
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
variable {D : D7} (X : HidaSetting D)
end MassDataIdxSteps


