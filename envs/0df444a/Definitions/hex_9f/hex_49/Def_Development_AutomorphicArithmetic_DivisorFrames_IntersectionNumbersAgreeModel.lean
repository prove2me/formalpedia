-- Prove2me | Definitions.hex_9f.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumbersAgreeModel
-- name    : Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumbersAgreeModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:39:02.822991+00:00
-- url     : https://prove2.me/theorems/9f490162-3cf8-5f58-b4c6-f88bccff1dd6
-- title:
--   Intersection Numbers Agree Model
-- statement:
--   Definitions and structural lemmas for Intersection Numbers Agree Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IntersectionNumbersAgreeModel.lean

import Mathlib
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumberPullbackDegree
import Definitions.hex_c5.hex_e3.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsNormalCommonModel
import Definitions.hex_60.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_PullCartierPicAgree
import Definitions.hex_8c.hex_a4.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericPointResidueDegree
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


