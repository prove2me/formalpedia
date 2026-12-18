-- Prove2me | Definitions.hex_1c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaMemberThroughModelPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaMemberThroughModelPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:28:47.465071+00:00
-- url     : https://prove2.me/theorems/1cb1e5aa-fbb3-54ac-95ee-10eef93bb15c
-- title:
--   Exists Theta Member Through Model Point
-- statement:
--   Definitions and structural lemmas for Exists Theta Member Through Model Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaMemberThroughModelPoint.lean

import Mathlib
import Definitions.hex_c0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinModelGenericFibreIsPullbackThetaSystemStatement
import Definitions.hex_89.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationAtCompleteTraitOfModelStatement
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_35.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolOfSecondQuotient
import Definitions.hex_51.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedCoverPullbackSemiAbelianModel
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceUniqueLiftAnyField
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
noncomputable section
namespace GlobalTheory.GSep.Thru
end GlobalTheory.GSep.Thru


