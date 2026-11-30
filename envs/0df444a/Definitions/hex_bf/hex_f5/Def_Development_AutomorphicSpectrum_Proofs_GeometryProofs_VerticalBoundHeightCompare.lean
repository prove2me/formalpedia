-- Prove2me | Definitions.hex_bf.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalBoundHeightCompare
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalBoundHeightCompare
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:44.892158+00:00
-- url     : https://prove2.me/theorems/bff5357d-964b-5eb3-a286-f2c0747821f5
-- title:
--   Vertical Bound Height Compare
-- statement:
--   Definitions and structural lemmas for Vertical Bound Height Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/VerticalBoundHeightCompare.lean

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
namespace GlobalTheory.CompanionTheory.Ar.Ht.UnitHt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end GlobalTheory.CompanionTheory.Ar.Ht.UnitHt


