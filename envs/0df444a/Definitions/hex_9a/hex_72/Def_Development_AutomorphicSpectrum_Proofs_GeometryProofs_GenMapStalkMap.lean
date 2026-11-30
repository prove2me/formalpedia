-- Prove2me | Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:08:09.403608+00:00
-- url     : https://prove2.me/theorems/9a72639f-6dca-4490-af4e-429b64f4d731
-- title:
--   Gen Map Stalk Map
-- statement:
--   Definitions and structural lemmas for Gen Map Stalk Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenMapStalkMap.lean

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.RegAtDom
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {X' : Scheme.{0}} {Ω' : Type} [Field Ω']
end GlobalTheory.CompanionTheory.Ar.RegAtDom


