-- Prove2me | Definitions.hex_ff.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAverage
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAverage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:51:31.076735+00:00
-- url     : https://prove2.me/theorems/ff56f4dd-9519-4b6c-839f-c32515bd3ae9
-- title:
--   Exists Average
-- statement:
--   Definitions and structural lemmas for Exists Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAverage.lean

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviEmbMulSingle
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.WordGrowth
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} {J : Subgroup G}
end GlobalTheory.WordGrowth


