-- Prove2me | Definitions.hex_df.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentredPureFiniteExtensionDeeperModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentredPureFiniteExtensionDeeperModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:39:27.091734+00:00
-- url     : https://prove2.me/theorems/dfdc3f92-fb38-5bd2-bcb7-007f39f034c9
-- title:
--   Exists Centred Pure Finite Extension Deeper Model
-- statement:
--   Definitions and structural lemmas for Exists Centred Pure Finite Extension Deeper Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentredPureFiniteExtensionDeeperModel.lean

import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupStalkNoetherianNormalFractionRing
import Definitions.hex_23.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureGaloisFiniteAutGroupInvariants
import Definitions.hex_fc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionDegreeDvdCardInvariantsStatement
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteNormalIntegralClosureUnitDegreeStatement
import Definitions.hex_8c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLiftInvariantExtensionLocalisationStatement
import Definitions.hex_ee.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkHomStalkMapEqFunctionFieldExtensionStatement
import Definitions.hex_09.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteStalkGermQuotientIntegralUnitDenominatorStatement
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
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


