-- Prove2me | Definitions.hex_6b.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseConstantsRegularStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseConstantsRegularStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:20:34.471526+00:00
-- url     : https://prove2.me/theorems/6bc66b47-f3cb-42b1-bd07-a0cffd34c3d6
-- title:
--   Base Constants Regular Statement
-- statement:
--   Definitions and structural lemmas for Base Constants Regular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BaseConstantsRegularStatement.lean

import Mathlib
import Definitions.hex_b1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseConstantsRegular
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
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
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ


