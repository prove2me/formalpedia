-- Prove2me | Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NormalisedDegreeCmEigenLineEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NormalisedDegreeCmEigenLineEqStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:03:28.668781+00:00
-- url     : https://prove2.me/theorems/a8fa1cbf-a511-5189-86df-c89a2979c631
-- title:
--   Normalised Degree Cm Eigen Line Eq Statement
-- statement:
--   Definitions and structural lemmas for Normalised Degree Cm Eigen Line Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/NormalisedDegreeCmEigenLineEqStatement.lean

import Mathlib
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NormalisedDegreeCmEigenLineEq
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF


