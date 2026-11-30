-- Prove2me | Definitions.hex_1c.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitB
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:40.044112+00:00
-- url     : https://prove2.me/theorems/1c9d4e6f-ada3-5303-a820-e70a6354e6c2
-- title:
--   Split B
-- statement:
--   Definitions and structural lemmas for Split B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/SplitB.lean

import Definitions.hex_41.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
open PI.LocMassTypW
end PI.LocMassTypS


