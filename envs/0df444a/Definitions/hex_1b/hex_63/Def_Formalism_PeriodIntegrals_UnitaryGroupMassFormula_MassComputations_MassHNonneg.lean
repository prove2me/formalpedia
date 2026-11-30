-- Prove2me | Definitions.hex_1b.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassHNonneg
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassHNonneg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:59:00.228056+00:00
-- url     : https://prove2.me/theorems/1b633427-d475-574c-8fc3-b6f297b13edd
-- title:
--   Mass HNonneg
-- statement:
--   Definitions and structural lemmas for Mass HNonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MassHNonneg.lean

import Definitions.hex_26.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StabFiniteOf
import Definitions.hex_20.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassUnfoldHolds
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA
import Definitions.hex_56.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_CountableRatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
namespace MassDataMassesW
end MassDataMassesW


