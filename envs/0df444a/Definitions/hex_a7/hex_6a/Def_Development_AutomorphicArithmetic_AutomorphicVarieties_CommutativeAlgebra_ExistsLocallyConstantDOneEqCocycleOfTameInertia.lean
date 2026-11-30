-- Prove2me | Definitions.hex_a7.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLocallyConstantDOneEqCocycleOfTameInertia
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLocallyConstantDOneEqCocycleOfTameInertia
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:13.440774+00:00
-- url     : https://prove2.me/theorems/a76a77c0-34da-5f84-b563-7311c25a5f40
-- title:
--   Exists Locally Constant DOne Eq Cocycle Of Tame Inertia
-- statement:
--   Definitions and structural lemmas for Exists Locally Constant DOne Eq Cocycle Of Tame Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ExistsLocallyConstantDOneEqCocycleOfTameInertia.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
def cocycleTrivializationOnPowers {k Γ M : Type} [Field k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Representation k Γ M) (κ : Γ × Γ → M) (x : Γ) : ℕ → M
  | 0 => κ (1, 1)
  | n + 1 => ρ x (cocycleTrivializationOnPowers ρ κ x n) - κ (x, x ^ n)


