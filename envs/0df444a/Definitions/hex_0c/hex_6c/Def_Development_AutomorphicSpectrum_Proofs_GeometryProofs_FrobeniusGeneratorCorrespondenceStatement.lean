-- Prove2me | Definitions.hex_0c.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusGeneratorCorrespondenceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusGeneratorCorrespondenceStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:23:28.056571+00:00
-- url     : https://prove2.me/theorems/0c6c0c9d-f756-59ec-a5bc-a70dc671e16d
-- title:
--   Frobenius Generator Correspondence Statement
-- statement:
--   Definitions and structural lemmas for Frobenius Generator Correspondence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusGeneratorCorrespondenceStatement.lean

import Mathlib
import Definitions.hex_e4.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusGeneratorCorrespondence
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


