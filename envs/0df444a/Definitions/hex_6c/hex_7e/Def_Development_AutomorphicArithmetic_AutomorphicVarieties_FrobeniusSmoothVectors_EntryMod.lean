-- Prove2me | Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:18.559882+00:00
-- url     : https://prove2.me/theorems/6c7e62b4-742f-4298-be90-5f16a583b5aa
-- title:
--   Entry Mod
-- statement:
--   Definitions and structural lemmas for Entry Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
namespace UpperTheory.V.Fr.PF
section Gen
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}
end Gen
end UpperTheory.V.Fr.PF


