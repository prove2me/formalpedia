-- Prove2me | Definitions.hex_39.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantValuationLeCommonBoundMulMonomial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantValuationLeCommonBoundMulMonomial
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:33:28.744285+00:00
-- url     : https://prove2.me/theorems/392c80eb-c3c8-5094-a878-5e9b40f1fc94
-- title:
--   Theta Constant Valuation Le Common Bound Mul Monomial
-- statement:
--   Definitions and structural lemmas for Theta Constant Valuation Le Common Bound Mul Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantValuationLeCommonBoundMulMonomial.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_ee.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRValuationCompleteNormalLocalStatement
import Definitions.hex_39.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberBaseChangeInjectiveLocalHomStatement
import Definitions.hex_93.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantDvdPowOverDvrStatement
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
namespace GlobalTheory.GSep.DivBound
end GlobalTheory.GSep.DivBound


