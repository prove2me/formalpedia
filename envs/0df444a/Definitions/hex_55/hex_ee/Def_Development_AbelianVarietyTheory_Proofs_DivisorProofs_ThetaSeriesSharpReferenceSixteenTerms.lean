-- Prove2me | Definitions.hex_55.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesSharpReferenceSixteenTerms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesSharpReferenceSixteenTerms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:22:02.253662+00:00
-- url     : https://prove2.me/theorems/55ee51ed-4531-50b6-8aee-cf4d4e49ccdf
-- title:
--   Theta Series Sharp Reference Sixteen Terms
-- statement:
--   Definitions and structural lemmas for Theta Series Sharp Reference Sixteen Terms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesSharpReferenceSixteenTerms.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_48.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DescendToThetaConstantFieldStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_14.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreEighthPowerThetaObjectSubfieldStatement
import Definitions.hex_7a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePrimeToCharTorsionRationalStatement
import Definitions.hex_ca.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibrePointTransferFixedModelStatement
import Definitions.hex_6f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistFibreIso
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
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


