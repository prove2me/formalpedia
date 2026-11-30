-- Prove2me | Definitions.hex_ba.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorDvdFieldConductorOfMem
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorDvdFieldConductorOfMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:54:29.144633+00:00
-- url     : https://prove2.me/theorems/bab721ff-3a25-5d54-a7d5-6d4e65e96803
-- title:
--   Conductor Dvd Field Conductor Of Mem
-- statement:
--   Definitions and structural lemmas for Conductor Dvd Field Conductor Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ConductorDvdFieldConductorOfMem.lean

import Definitions.hex_1b.hex_86.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsHostDataWild
import Definitions.hex_e8.hex_5c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HostDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] {n d q₁ : ℕ} {ch ps : DirichletCharacter ℂ N}
  {Y : Subgroup (DirichletCharacter ℂ N)}
end KStar.Ram


