-- Prove2me | Definitions.hex_9a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharacterCoxeterTorusInvEqAtInverse
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharacterCoxeterTorusInvEqAtInverse
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T19:17:49.48108+00:00
-- url     : https://prove2.me/theorems/9a2e1810-61a5-53a0-b650-20acf7183bae
-- title:
--   Green Cuspidal Character Coxeter Torus Inv Eq At Inverse
-- statement:
--   Definitions and structural lemmas for Green Cuspidal Character Coxeter Torus Inv Eq At Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharacterCoxeterTorusInvEqAtInverse.lean

import Mathlib
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
namespace GlobalTheory.CuspInv
open GlobalTheory.IndefiniteRowSideFullHecke
def mirrorEquiv (k : Type) [Field k] : k[X] ≃* k[X] where
  toFun := mirror
  invFun := mirror
  left_inv := fun f => mirror_mirror f
  right_inv := fun f => mirror_mirror f
  map_mul' := fun f g => mirror_mul_of_domain f g
end GlobalTheory.CuspInv


