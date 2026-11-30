-- Prove2me | Definitions.hex_7f.hex_c7.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_KrullDomain
-- name    : GroundTheory_ArithmeticGeometry_ToricVarieties_KrullDomain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:08:29.735812+00:00
-- url     : https://prove2.me/theorems/7fc75bfa-bbbd-4506-8cf6-595fa96433bb
-- title:
--   Krull Domain
-- statement:
--   Definitions and structural lemmas for Krull Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ToricVarieties/KrullDomain.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.Toric
variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
end GroundTheory.Arith.Toric


