-- Prove2me | Definitions.hex_32.hex_9a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_NotAboveTransGenSelf
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_NotAboveTransGenSelf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:40:51.190379+00:00
-- url     : https://prove2.me/theorems/329afd15-5ab1-5d31-ac8d-f0356bd8e51a
-- title:
--   Not Above Trans Gen Self
-- statement:
--   Definitions and structural lemmas for Not Above Trans Gen Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/NotAboveTransGenSelf.lean

import Definitions.hex_af.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
namespace PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def Above (a b : IrrGL k) : Prop := 0 < a.1 ∧ ∃ j : ℕ, 0 < j ∧ a = b.nu (j : ℕ)
end PositivityTheory.Exh
end


