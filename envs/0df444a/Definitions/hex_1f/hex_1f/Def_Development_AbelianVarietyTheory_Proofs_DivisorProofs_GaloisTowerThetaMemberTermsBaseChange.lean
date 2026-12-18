-- Prove2me | Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTowerThetaMemberTermsBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTowerThetaMemberTermsBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:52:12.805498+00:00
-- url     : https://prove2.me/theorems/1f1ffa49-d3c4-5258-b4c5-2d24cfcf4daf
-- title:
--   Galois Tower Theta Member Terms Base Change
-- statement:
--   Definitions and structural lemmas for Galois Tower Theta Member Terms Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTowerThetaMemberTermsBaseChange.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
import Definitions.hex_be.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotTwistSumZeroFamily
import Definitions.hex_bc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTowerFramesPullbackConstantRootStatement
import Definitions.hex_35.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointsTransportedFramesStatement
import Definitions.hex_c3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermsWitnessesBaseChangeAlongTowerStatement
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
open GlobalTheory.Poinc.Sep.BaseTerms
noncomputable section
namespace GlobalTheory.GSep.BaseTerms
end GlobalTheory.GSep.BaseTerms


