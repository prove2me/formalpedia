-- Prove2me | Definitions.hex_15.hex_95.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_StepV0Stable
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_StepV0Stable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T10:03:37.188377+00:00
-- url     : https://prove2.me/theorems/15958eb9-1fde-5e8a-b6a9-c282385be273
-- title:
--   Step V0 Stable
-- statement:
--   Definitions and structural lemmas for Step V0 Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/StepV0Stable.lean

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ
namespace Grp
namespace P_V0stable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end P_V0stable
end Grp
end UpperTheory.TNZ


