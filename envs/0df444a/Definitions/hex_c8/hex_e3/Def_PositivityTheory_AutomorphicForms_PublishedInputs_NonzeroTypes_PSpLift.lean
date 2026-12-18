-- Prove2me | Definitions.hex_c8.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLift
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T10:42:41.532344+00:00
-- url     : https://prove2.me/theorems/c8e3a708-a993-567f-9369-b6b51928957e
-- title:
--   PSp Lift
-- statement:
--   Definitions and structural lemmas for PSp Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLift.lean

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_14.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmooth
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
namespace UpperTheory.TNZ.Grp.P_spLift
variable {Γ V W : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end UpperTheory.TNZ.Grp.P_spLift
namespace UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.TNZ.Grp


