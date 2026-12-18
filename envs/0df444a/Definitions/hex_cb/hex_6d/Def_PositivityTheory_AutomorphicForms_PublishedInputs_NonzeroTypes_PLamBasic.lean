-- Prove2me | Definitions.hex_cb.hex_6d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamBasic
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamBasic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T09:46:53.21201+00:00
-- url     : https://prove2.me/theorems/cb6da695-47fa-5cb5-aa43-c4bc16ecd56f
-- title:
--   PLam Basic
-- statement:
--   Definitions and structural lemmas for PLam Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamBasic.lean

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
namespace UpperTheory.TNZ.Grp.P_lamBasic
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.TNZ.Grp.P_lamBasic
namespace UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_lamBasic
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.TNZ.Grp


