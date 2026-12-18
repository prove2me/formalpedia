-- Prove2me | Definitions.hex_52.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupTowerBaseChangeMember
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupTowerBaseChangeMember
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:32:52.849963+00:00
-- url     : https://prove2.me/theorems/522cb60f-f5a0-591b-9976-becfa88cd5b9
-- title:
--   Exists Theta Setup Tower Base Change Member
-- statement:
--   Definitions and structural lemmas for Exists Theta Setup Tower Base Change Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSetupTowerBaseChangeMember.lean

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackPasteFactorisationStatement
import Definitions.hex_8d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoPullbackCommSquareStatement
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperThetaRingRegularAtExtensionPointStatement
import Definitions.hex_2e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperThetaValueImageEqImageValueStatement
import Definitions.hex_c6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperThetaValueGaloisConjugateExtensionStatement
import Definitions.hex_21.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeFiniteInjectiveCompleteNormalStatement
import Definitions.hex_7c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTowerMemberTermsBaseChangeStatement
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
namespace GlobalTheory
end GlobalTheory


