-- Prove2me | Definitions.hex_ce.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtends
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtends
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:14.497051+00:00
-- url     : https://prove2.me/theorems/ce319bfc-17b8-5756-84cc-55a44afd920c
-- title:
--   Local Lie Model Extends
-- statement:
--   Definitions and structural lemmas for Local Lie Model Extends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalLieModelExtends.lean

import Mathlib
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LieSections
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.LieVB
variable {X : Scheme.{0}} {G : Over X} [GrpObj G]
variable [Smooth G.hom] [IsCommMonObj G]
end GlobalTheory.CompanionTheory.Ar.LieSections
namespace GlobalTheory.CompanionTheory.Ar.LieSections
end GlobalTheory.CompanionTheory.Ar.LieSections
namespace GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar


