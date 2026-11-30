-- Prove2me | Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:43:49.949904+00:00
-- url     : https://prove2.me/theorems/784488d9-2193-46b7-b1ab-3c06adab82f5
-- title:
--   Gr Gen Of Is Flag VBOn
-- statement:
--   Definitions and structural lemmas for Gr Gen Of Is Flag VBOn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GrGenOfIsFlagVBOn.lean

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
namespace GlobalTheory.CompanionTheory.Ar.Flag
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
end GlobalTheory.CompanionTheory.Ar.Flag


