-- Prove2me | Definitions.hex_87.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtSwap
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtSwap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:24.006184+00:00
-- url     : https://prove2.me/theorems/878e8dd0-0299-5b06-a596-9e8ec9bb1b94
-- title:
--   Juxt Swap
-- statement:
--   Definitions and structural lemmas for Juxt Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/JuxtSwap.lean

import Definitions.hex_cc.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtDefs
import Definitions.hex_71.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistInjectiveStatement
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


