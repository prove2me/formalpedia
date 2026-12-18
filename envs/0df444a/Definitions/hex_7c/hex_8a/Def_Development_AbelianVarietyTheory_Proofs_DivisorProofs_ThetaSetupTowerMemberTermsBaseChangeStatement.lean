-- Prove2me | Definitions.hex_7c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTowerMemberTermsBaseChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTowerMemberTermsBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:16:23.365581+00:00
-- url     : https://prove2.me/theorems/7c8ac700-6e13-50bb-9896-c2cf9a539478
-- title:
--   Theta Setup Tower Member Terms Base Change Statement
-- statement:
--   Definitions and structural lemmas for Theta Setup Tower Member Terms Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSetupTowerMemberTermsBaseChangeStatement.lean

import Mathlib
import Definitions.hex_b9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTowerMemberTermsBaseChange
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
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


