-- Prove2me | Definitions.hex_16.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomMumfordGeneratorNormalisedOriginStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomMumfordGeneratorNormalisedOriginStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:47:28.073783+00:00
-- url     : https://prove2.me/theorems/16982d76-319c-5491-91b8-cb7d941ce566
-- title:
--   Exists Hom Mumford Generator Normalised Origin Statement
-- statement:
--   Definitions and structural lemmas for Exists Hom Mumford Generator Normalised Origin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomMumfordGeneratorNormalisedOriginStatement.lean

import Mathlib
import Definitions.hex_8c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomMumfordGeneratorNormalisedOrigin
import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MK
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory.HomMum


