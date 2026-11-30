-- Prove2me | Definitions.hex_d4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:16:31.199292+00:00
-- url     : https://prove2.me/theorems/d495defc-7251-54a9-b2df-409116d53244
-- title:
--   Im AGNonunit
-- statement:
--   Definitions and structural lemmas for Im AGNonunit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAGNonunit.lean

import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Definitions.hex_5f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatOpenCompact
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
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
open scoped TensorProduct Matrix Pointwise
variable {D : D7} (X : HidaSetting D)
def eC : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F := 1 - X.ew - sigA X.B.I X.ew
end MassDataIdxSteps


