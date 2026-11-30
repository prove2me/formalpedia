-- Prove2me | Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
-- name    : Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:00.290326+00:00
-- url     : https://prove2.me/theorems/9bbfd61b-47d9-578d-b44d-720d31089dfa
-- title:
--   Etale Locally Kummer Roots Of Units Of Invertible Order
-- statement:
--   Definitions and structural lemmas for Etale Locally Kummer Roots Of Units Of Invertible Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
namespace LateralTheory.EtaleFoundations.PrimLocKumPf
noncomputable abbrev kpol {A : Type} [CommRing A] (q : ℕ) (u : A) : A[X] := X ^ q - C u
end LateralTheory.EtaleFoundations.PrimLocKumPf


