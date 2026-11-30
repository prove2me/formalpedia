-- Prove2me | Definitions.hex_56.hex_23.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushNumEq
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushNumEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:09.431371+00:00
-- url     : https://prove2.me/theorems/5623f744-e8a4-53e3-8ecf-67b5c770e974
-- title:
--   Deg Push Num Eq
-- statement:
--   Definitions and structural lemmas for Deg Push Num Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushNumEq.lean

import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)]
end SheetDecomposition


