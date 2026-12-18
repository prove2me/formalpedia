-- Prove2me | Definitions.hex_e8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapStalkHomFromSpecStalk
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapStalkHomFromSpecStalk
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:30:23.10943+00:00
-- url     : https://prove2.me/theorems/e83b49dd-37b4-5079-b00b-7de1995d8981
-- title:
--   Sp Map Stalk Hom From Spec Stalk
-- statement:
--   Definitions and structural lemmas for Sp Map Stalk Hom From Spec Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpMapStalkHomFromSpecStalk.lean

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_72.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExistsAfterFiniteExtensionOfCompleteDVRStatement
import Definitions.hex_60.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedMemberOfRefinedUniformisationStatement
import Definitions.hex_d6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelModuliTraitPeriodsMonomialPosDefStatement
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupStalkNoetherianNormalFractionRing
import Definitions.hex_35.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolOfSecondQuotient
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
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


