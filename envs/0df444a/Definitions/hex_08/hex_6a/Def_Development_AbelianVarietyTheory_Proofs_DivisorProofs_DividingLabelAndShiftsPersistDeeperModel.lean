-- Prove2me | Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingLabelAndShiftsPersistDeeperModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingLabelAndShiftsPersistDeeperModel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:56:51.892508+00:00
-- url     : https://prove2.me/theorems/086af430-a954-599f-9a4d-8c03a9a74ce2
-- title:
--   Dividing Label And Shifts Persist Deeper Model
-- statement:
--   Definitions and structural lemmas for Dividing Label And Shifts Persist Deeper Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividingLabelAndShiftsPersistDeeperModel.lean

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_6a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentredPureFiniteExtensionDeeperModelStatement
import Definitions.hex_3f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupTowerBaseChangeMemberStatement
import Definitions.hex_d3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingThetaConstantsGenerateIntegralTorsionLabStatement
import Definitions.hex_3a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemberTermsIntegralUnitShiftStatement
import Definitions.hex_84.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointWithTermsLabelClassZeroStatement
import Definitions.hex_14.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingLabelStaysDividingDeeperModelStatement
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


