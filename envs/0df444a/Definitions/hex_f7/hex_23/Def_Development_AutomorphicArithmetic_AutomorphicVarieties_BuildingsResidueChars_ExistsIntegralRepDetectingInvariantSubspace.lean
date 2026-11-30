-- Prove2me | Definitions.hex_f7.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntegralRepDetectingInvariantSubspace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntegralRepDetectingInvariantSubspace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:15:41.385181+00:00
-- url     : https://prove2.me/theorems/f723abd8-257c-42f7-a7ee-ffe321f7e882
-- title:
--   Exists Integral Rep Detecting Invariant Subspace
-- statement:
--   Definitions and structural lemmas for Exists Integral Rep Detecting Invariant Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsIntegralRepDetectingInvariantSubspace.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace UpperTheory.V
def transl (R : Type) [CommRing R] {G : Type} [Group G] (g : G) : (G → R) →ₗ[R] (G → R) where
  toFun x := fun h => x (g⁻¹ * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end UpperTheory.V


