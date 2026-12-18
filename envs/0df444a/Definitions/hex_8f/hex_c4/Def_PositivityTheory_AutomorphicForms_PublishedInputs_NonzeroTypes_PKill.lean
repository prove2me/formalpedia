-- Prove2me | Definitions.hex_8f.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PKill
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PKill
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T09:54:52.09466+00:00
-- url     : https://prove2.me/theorems/8fc4153b-979d-5eaa-b832-2ca9f420e3cf
-- title:
--   PKill
-- statement:
--   Definitions and structural lemmas for PKill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PKill.lean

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
namespace UpperTheory.TNZ.Grp.P_kill
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
end UpperTheory.TNZ.Grp.P_kill
namespace UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
end UpperTheory.TNZ.Grp


