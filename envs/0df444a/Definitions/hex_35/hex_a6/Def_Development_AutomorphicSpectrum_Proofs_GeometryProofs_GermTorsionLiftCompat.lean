-- Prove2me | Definitions.hex_35.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermTorsionLiftCompat
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermTorsionLiftCompat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:34:51.443707+00:00
-- url     : https://prove2.me/theorems/35a69d57-e195-5976-b513-f22bdfe0bfa7
-- title:
--   Germ Torsion Lift Compat
-- statement:
--   Definitions and structural lemmas for Germ Torsion Lift Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermTorsionLiftCompat.lean

import Mathlib
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_10.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointCompositionStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Coc.TestPair
end GlobalTheory.CompanionTheory.Ar.Coc.TestPair


