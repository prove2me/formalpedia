-- Prove2me | Definitions.hex_38.hex_d9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PDUnit
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PDUnit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T10:10:55.524485+00:00
-- url     : https://prove2.me/theorems/38d9de10-6db3-52b8-81a1-b290663df313
-- title:
--   PDUnit
-- statement:
--   Definitions and structural lemmas for PDUnit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PDUnit.lean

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
namespace UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
namespace P_DUnit
end P_DUnit
end UpperTheory.TNZ.Grp


