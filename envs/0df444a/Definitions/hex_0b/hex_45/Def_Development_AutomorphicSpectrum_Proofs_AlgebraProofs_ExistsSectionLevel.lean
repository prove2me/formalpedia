-- Prove2me | Definitions.hex_0b.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSectionLevel
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSectionLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:42:58.602815+00:00
-- url     : https://prove2.me/theorems/0b45a177-d1d4-55d1-be89-7c8e08845385
-- title:
--   Exists Section Level
-- statement:
--   Definitions and structural lemmas for Exists Section Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSectionLevel.lean

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] {L L' : Type} [AddCommGroup L] [Module O L] [AddCommGroup L']
  [Module O L'] {B : LinearMap.BilinForm ℤ L} {B' : LinearMap.BilinForm ℤ L'}
end GlobalTheory.CompanionTheory.Ar


