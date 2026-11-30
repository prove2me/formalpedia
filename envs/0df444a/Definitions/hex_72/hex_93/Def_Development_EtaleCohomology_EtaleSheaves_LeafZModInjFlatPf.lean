-- Prove2me | Definitions.hex_72.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafZModInjFlatPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafZModInjFlatPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:56:28.841845+00:00
-- url     : https://prove2.me/theorems/72931d0d-76c6-5514-9df1-eeedf911b47e
-- title:
--   Leaf ZMod Inj Flat Pf
-- statement:
--   Definitions and structural lemmas for Leaf ZMod Inj Flat Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafZModInjFlatPf.lean

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace LateralTheory.E.LeafZModInjFlatPf
universe v
instance pir_zmod (q : ℕ) : IsPrincipalIdealRing (ZMod q) :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod q)) ZMod.intCast_surjective
instance pir_ulift (q : ℕ) : IsPrincipalIdealRing (ULift.{1} (ZMod q)) :=
  IsPrincipalIdealRing.of_surjective (ULift.ringEquiv.{0, 1} (R := ZMod q)).symm
    (ULift.ringEquiv.{0, 1} (R := ZMod q)).symm.surjective
end LateralTheory.E.LeafZModInjFlatPf


