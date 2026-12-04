-- Prove2me | Definitions.hex_8e.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianGenericIsoExtendsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianGenericIsoExtendsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:06:02.870976+00:00
-- url     : https://prove2.me/theorems/8ef77552-ce44-5f1b-b0b1-b90bb7e0b6d1
-- title:
--   Semiabelian Generic Iso Extends Statement
-- statement:
--   Definitions and structural lemmas for Semiabelian Generic Iso Extends Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianGenericIsoExtendsStatement.lean

import Mathlib
import Definitions.hex_83.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianGenericIsoExtends
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar


