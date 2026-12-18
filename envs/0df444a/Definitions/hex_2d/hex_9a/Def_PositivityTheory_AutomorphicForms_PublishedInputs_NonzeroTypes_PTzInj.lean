-- Prove2me | Definitions.hex_2d.hex_9a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTzInj
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTzInj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T09:49:41.924073+00:00
-- url     : https://prove2.me/theorems/2d9ac766-40dd-5751-ac12-6a64ccf45a1c
-- title:
--   PTz Inj
-- statement:
--   Definitions and structural lemmas for PTz Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTzInj.lean

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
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
namespace UpperTheory.TNZ.Grp.P_TzInj
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
end UpperTheory.TNZ.Grp.P_TzInj
namespace UpperTheory.TNZ.Grp
open P_TzInj
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.TNZ.Grp


