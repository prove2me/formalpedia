-- Prove2me | Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCharDescent
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCharDescent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:18:23.517979+00:00
-- url     : https://prove2.me/theorems/b151ab78-975e-5c3d-acab-c6168f258daf
-- title:
--   Exists Char Descent
-- statement:
--   Definitions and structural lemmas for Exists Char Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCharDescent.lean

import Mathlib
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
namespace GlobalTheory.TwistChoice
section Place
variable {L : Type} [Field L] [NumberField L] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Place
end GlobalTheory.TwistChoice
end


