-- Prove2me | Definitions.hex_ea.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:08:47.582192+00:00
-- url     : https://prove2.me/theorems/ead43a3a-f1de-4953-b4ed-f9a6a3966f18
-- title:
--   Lattice Span Projection Bound
-- statement:
--   Definitions and structural lemmas for Lattice Span Projection Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeSpanProjectionBound.lean

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Frames
open GlobalTheory.CompanionTheory.Ar
variable {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {i : Ω₀ →+* Ω} {Li Li₀ : Type} [AddCommGroup Li] [Module Ω Li]
  [AddCommGroup Li₀] [Module Ω₀ Li₀] {ι : Li₀ →+ Li}
end GlobalTheory.CompanionTheory.Ar.Frames


