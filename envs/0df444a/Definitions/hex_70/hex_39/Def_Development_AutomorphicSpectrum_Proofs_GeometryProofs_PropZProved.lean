-- Prove2me | Definitions.hex_70.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropZProved
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropZProved
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:32.869138+00:00
-- url     : https://prove2.me/theorems/70391801-9d7e-5b2a-99e0-96ad06fc9b94
-- title:
--   Prop ZProved
-- statement:
--   Definitions and structural lemmas for Prop ZProved, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PropZProved.lean

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_1f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedSpecialFibreConstantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat.PropZPf
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end GlobalTheory.CompanionTheory.Ar.Flat.PropZPf


