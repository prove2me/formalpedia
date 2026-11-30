-- Prove2me | Definitions.hex_b6.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantSmoothMapCoords
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantSmoothMapCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:23:10.944451+00:00
-- url     : https://prove2.me/theorems/b6550415-2636-4a34-9db7-c8b7188c4a42
-- title:
--   Dominant Smooth Map Coords
-- statement:
--   Definitions and structural lemmas for Dominant Smooth Map Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominantSmoothMapCoords.lean

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.ChartSmooth
open GlobalTheory.CompanionTheory.Ar.ChartFin
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {X' : Scheme.{0}} {Ω' : Type} [Field Ω']
end GlobalTheory.CompanionTheory.Ar.ChartSmooth


