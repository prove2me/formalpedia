-- Prove2me | Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalCompactificationExtensionOfCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalCompactificationExtensionOfCover
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:07:32.890655+00:00
-- url     : https://prove2.me/theorems/683fc8fe-7d44-5d4b-a400-c863f0c5823c
-- title:
--   Exists Minimal Compactification Extension Of Cover
-- statement:
--   Definitions and structural lemmas for Exists Minimal Compactification Extension Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMinimalCompactificationExtensionOfCover.lean

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Definitions.hex_77.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportGeneratorLbPowToAmpleBundleStatement
import Definitions.hex_2c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralHodgeBundleGeneratorStatement
import Definitions.hex_7b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFourthPowerUnderIsogeny
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
open GlobalTheory.SiegJoin
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TozCore
end GlobalTheory.TozCore


