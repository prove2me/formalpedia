-- Prove2me | Definitions.hex_1f.hex_8a.Def_Development_EtaleCohomology_TateTwists_TtTensGePf
-- name    : Development_EtaleCohomology_TateTwists_TtTensGePf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:29:48.770171+00:00
-- url     : https://prove2.me/theorems/1f8a97f3-241f-5ba2-841f-91e8bce48b4f
-- title:
--   Tt Tens Ge Pf
-- statement:
--   Definitions and structural lemmas for Tt Tens Ge Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensGePf.lean

import Definitions.hex_67.hex_aa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTwistedResolutionOfExistenceBoundAndS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
def tens_univ_ge : Prop :=
  ∀ (R : Type) [CommRing R] {I J K : Cx R} (τ : Pair I J K), τ.IsTensor →
    (I.IsStrictlyGE 0 → J.IsStrictlyGE 0 → K.IsStrictlyGE 0)
end LateralTheory.EtaleFoundations


