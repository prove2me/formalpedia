-- Prove2me | Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:40:56.836064+00:00
-- url     : https://prove2.me/theorems/eef87819-011b-40a0-a99e-1519f93c7841
-- title:
--   Comp Eq Embedding
-- statement:
--   Definitions and structural lemmas for Comp Eq Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteEtaGenerators/CompEqEmbedding.lean

import Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host
namespace PI.EtaInfGenW
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
end PI.EtaInfGenW


