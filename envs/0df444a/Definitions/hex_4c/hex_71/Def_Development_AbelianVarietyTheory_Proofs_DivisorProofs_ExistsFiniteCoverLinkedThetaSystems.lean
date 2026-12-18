-- Prove2me | Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCoverLinkedThetaSystems
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCoverLinkedThetaSystems
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:22:06.123151+00:00
-- url     : https://prove2.me/theorems/4c71acab-f890-5a02-bc31-cf2a9b94d4b3
-- title:
--   Exists Finite Cover Linked Theta Systems
-- statement:
--   Definitions and structural lemmas for Exists Finite Cover Linked Theta Systems, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteCoverLinkedThetaSystems.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_c8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UOver
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGenericFibre
import Definitions.hex_2c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemRealisationRegularAtPrimeStatement
import Definitions.hex_6d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointsFiniteUnitaryModuliCoefficientFieldStatement
import Definitions.hex_41.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSurjectiveCoverFromOpensStatement
import Definitions.hex_f0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureNormalModelUnitaryModuliPoinStatement
import Definitions.hex_f6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSpreadUniversalAbelianSchemeStatement
import Definitions.hex_0c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryActionBaseChangeSubalgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.USep
open GlobalTheory.UCovSep
namespace GlobalTheory.UCovSep
end GlobalTheory.UCovSep


