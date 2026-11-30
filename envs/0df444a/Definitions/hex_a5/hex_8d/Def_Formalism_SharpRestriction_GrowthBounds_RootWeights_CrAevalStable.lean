-- Prove2me | Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:16.563795+00:00
-- url     : https://prove2.me/theorems/a58d676e-2cb3-5e64-b95b-ca965663ee24
-- title:
--   Cr Aeval Stable
-- statement:
--   Definitions and structural lemmas for Cr Aeval Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrAevalStable.lean

import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace Formalism.MainNotions.G.GLWeightTheory
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end Formalism.MainNotions.G.GLWeightTheory


