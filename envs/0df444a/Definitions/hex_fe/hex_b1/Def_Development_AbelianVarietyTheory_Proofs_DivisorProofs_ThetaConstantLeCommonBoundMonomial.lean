-- Prove2me | Definitions.hex_fe.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantLeCommonBoundMonomial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantLeCommonBoundMonomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:59:53.226242+00:00
-- url     : https://prove2.me/theorems/feb1c396-8989-5ad5-a565-61de9e92aa3d
-- title:
--   Theta Constant Le Common Bound Monomial
-- statement:
--   Definitions and structural lemmas for Theta Constant Le Common Bound Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantLeCommonBoundMonomial.lean

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_f3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveLabelHomLatticeModLevelThetaMember
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRValuationCompleteNormalLocal
import Definitions.hex_85.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UMemBaseChangeValues
import Definitions.hex_14.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValOfUnitMul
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
namespace GlobalTheory.Poinc.Sep.DivBound
end GlobalTheory.Poinc.Sep.DivBound


