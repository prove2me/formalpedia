-- Prove2me | Definitions.hex_77.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTorusTranslatesTwistedSums
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTorusTranslatesTwistedSums
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:21:46.191662+00:00
-- url     : https://prove2.me/theorems/77cbe931-d16b-56c1-bafb-1545e2694274
-- title:
--   Theta Constants Torus Translates Twisted Sums
-- statement:
--   Definitions and structural lemmas for Theta Constants Torus Translates Twisted Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsTorusTranslatesTwistedSums.lean

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_c3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTwistedSumSignEveryMemberStatement
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaExponentIndependentMemberStatement
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section


