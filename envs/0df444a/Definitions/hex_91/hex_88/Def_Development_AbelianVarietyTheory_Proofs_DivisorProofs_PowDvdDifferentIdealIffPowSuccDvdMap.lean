-- Prove2me | Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:47:25.04814+00:00
-- url     : https://prove2.me/theorems/9188dbe1-d6e8-5e96-b82e-19d9bef4caff
-- title:
--   Pow Dvd Different Ideal Iff Pow Succ Dvd Map
-- statement:
--   Definitions and structural lemmas for Pow Dvd Different Ideal Iff Pow Succ Dvd Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdDifferentIdealIffPowSuccDvdMap.lean

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
namespace GlobalTheory.TameDifferent
end GlobalTheory.TameDifferent
namespace GlobalTheory.TameDifferent
open nonZeroDivisors Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
end GlobalTheory.TameDifferent
namespace GlobalTheory.TameDifferent
open nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
end GlobalTheory.TameDifferent


