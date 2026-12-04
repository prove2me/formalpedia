-- Prove2me | Definitions.hex_8b.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtPOfFineUniq
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtPOfFineUniq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:40:33.594591+00:00
-- url     : https://prove2.me/theorems/8b612810-d7fa-5f99-abcb-851b1e82269c
-- title:
--   Juxt POf Fine Uniq
-- statement:
--   Definitions and structural lemmas for Juxt POf Fine Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/JuxtPOfFineUniq.lean

import Definitions.hex_1b.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtWords
import Definitions.hex_ae.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtShl
import Definitions.hex_87.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtSwap
import Definitions.hex_70.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtUniq
import Definitions.hex_1a.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
namespace PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.Exh
end


