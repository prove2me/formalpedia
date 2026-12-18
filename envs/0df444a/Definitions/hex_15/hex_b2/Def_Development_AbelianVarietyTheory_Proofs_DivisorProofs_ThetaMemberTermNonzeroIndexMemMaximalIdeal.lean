-- Prove2me | Definitions.hex_15.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermNonzeroIndexMemMaximalIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermNonzeroIndexMemMaximalIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:47:38.985526+00:00
-- url     : https://prove2.me/theorems/15b29cc8-067b-5a2e-82e4-62b5dcef80b2
-- title:
--   Theta Member Term Nonzero Index Mem Maximal Ideal
-- statement:
--   Definitions and structural lemmas for Theta Member Term Nonzero Index Mem Maximal Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberTermNonzeroIndexMemMaximalIdeal.lean

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_7f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelMemberTermMemMaximalIdeal
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_59.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricTorsionPointMemberHasLabelStatement
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIsUnitDividingThetaConstantNeZeroDvdStatement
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
namespace GlobalTheory.GSep.HighTerms
end GlobalTheory.GSep.HighTerms


