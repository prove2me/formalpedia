-- Prove2me | Definitions.hex_2f.hex_bd.Def_Development_AutomorphicArithmetic_DivisorFrames_DegreeMatchingFamilies
-- name    : Development_AutomorphicArithmetic_DivisorFrames_DegreeMatchingFamilies
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:51:50.573473+00:00
-- url     : https://prove2.me/theorems/2fbdc1ca-7c30-5618-b448-eef9562f2f02
-- title:
--   Degree Matching Families
-- statement:
--   Definitions and structural lemmas for Degree Matching Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/DegreeMatchingFamilies.lean

import Mathlib
import Definitions.hex_05.hex_ea.Def_Development_AutomorphicArithmetic_DivisorFrames_FunctionFieldEssFiniteTypeInt
import Definitions.hex_76.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsComplexEmbeddingExtension
import Definitions.hex_23.hex_8a.Def_Development_AutomorphicArithmetic_DivisorFrames_EqGenericPointOfIntegralDim
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo


