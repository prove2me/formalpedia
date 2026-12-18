-- Prove2me | Definitions.hex_08.hex_49.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpRes
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpRes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T10:36:26.461158+00:00
-- url     : https://prove2.me/theorems/0849ea73-63ea-5e91-ae10-dc8d4a87d055
-- title:
--   PSp Res
-- statement:
--   Definitions and structural lemmas for PSp Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpRes.lean

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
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
namespace UpperTheory.TNZ.Grp.P_spRes
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end P_spRes
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
end UpperTheory.TNZ.Grp


