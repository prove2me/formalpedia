-- Prove2me | Definitions.hex_e4.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_NegOneZpowSg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_NegOneZpowSg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:59:17.301677+00:00
-- url     : https://prove2.me/theorems/e4270c17-e786-5bc4-b51a-fa7fdb67bc0a
-- title:
--   Neg One Zpow Sg
-- statement:
--   Definitions and structural lemmas for Neg One Zpow Sg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/NegOneZpowSg.lean

import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpresDefs
import Definitions.hex_ee.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
section
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] {F : Frame l (ResidueField O)}
  (S : Space O F 3)
end


