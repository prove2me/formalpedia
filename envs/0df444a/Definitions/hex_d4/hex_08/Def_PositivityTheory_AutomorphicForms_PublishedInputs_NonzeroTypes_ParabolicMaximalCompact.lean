-- Prove2me | Definitions.hex_d4.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ParabolicMaximalCompact
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ParabolicMaximalCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:28:42.164181+00:00
-- url     : https://prove2.me/theorems/d408c48c-63f1-5a69-ae86-3b5809869c16
-- title:
--   Parabolic Maximal Compact
-- statement:
--   Definitions and structural lemmas for Parabolic Maximal Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ParabolicMaximalCompact.lean

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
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
namespace ParabolicMaximalCompact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end ParabolicMaximalCompact
end UpperTheory.TNZ


