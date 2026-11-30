-- Prove2me | Definitions.hex_2b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombTangentIffLinearSum
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombTangentIffLinearSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:10:31.642134+00:00
-- url     : https://prove2.me/theorems/2b3b66e7-b757-5a9d-a8f4-b4a529b711f9
-- title:
--   Is Comb Tangent Iff Linear Sum
-- statement:
--   Definitions and structural lemmas for Is Comb Tangent Iff Linear Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsCombTangentIffLinearSum.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_23.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombIdentityMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint


