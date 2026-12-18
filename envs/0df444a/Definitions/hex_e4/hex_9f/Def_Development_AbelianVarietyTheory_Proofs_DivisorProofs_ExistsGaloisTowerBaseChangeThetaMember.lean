-- Prove2me | Definitions.hex_e4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTowerBaseChangeThetaMember
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTowerBaseChangeThetaMember
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:22:02.83818+00:00
-- url     : https://prove2.me/theorems/e49f68a8-0c59-5f18-ab10-d62045999718
-- title:
--   Exists Galois Tower Base Change Theta Member
-- statement:
--   Definitions and structural lemmas for Exists Galois Tower Base Change Theta Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTowerBaseChangeThetaMember.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackPasteFactorisationStatement
import Definitions.hex_8d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoPullbackCommSquareStatement
import Definitions.hex_67.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationBaseChangeFiniteInjectiveStatement
import Definitions.hex_bc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValExtensionPointEqImageOfValStatement
import Definitions.hex_79.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRingRegularAtExtensionPointStatement
import Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTowerThetaMemberTermsBaseChangeStatement
import Definitions.hex_69.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValGaloisConjugateExtensionEqStatement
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
namespace GlobalTheory.GSep
end GlobalTheory.GSep


