-- Prove2me | Definitions.hex_dd.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamLevi
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamLevi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:41:08.426132+00:00
-- url     : https://prove2.me/theorems/dd9c66a1-ed06-598e-9f3e-ef01257feedd
-- title:
--   PLam Levi
-- statement:
--   Definitions and structural lemmas for PLam Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamLevi.lean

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
namespace P_lamLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
end P_lamLevi
end UpperTheory.TNZ


