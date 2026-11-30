-- Prove2me | Definitions.hex_d2.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundle
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:24.175003+00:00
-- url     : https://prove2.me/theorems/d221f715-340c-4614-a70a-670863a55b8c
-- title:
--   Lattice Tensor Power Line Bundle
-- statement:
--   Definitions and structural lemmas for Lattice Tensor Power Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeTensorPowerLineBundle.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
namespace LatTens
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end LatTens
end GlobalTheory.CompanionTheory.Ar


