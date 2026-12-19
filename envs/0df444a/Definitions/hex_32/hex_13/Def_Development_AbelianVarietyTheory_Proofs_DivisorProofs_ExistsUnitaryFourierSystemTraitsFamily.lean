-- Prove2me | Definitions.hex_32.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryFourierSystemTraitsFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryFourierSystemTraitsFamily
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T11:40:30.970773+00:00
-- url     : https://prove2.me/theorems/321358da-50ce-56b8-9ed9-f51c9074d618
-- title:
--   Exists Unitary Fourier System Traits Family
-- statement:
--   Definitions and structural lemmas for Exists Unitary Fourier System Traits Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryFourierSystemTraitsFamily.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_a6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryFourierSystemTraitsChartStatement
import Definitions.hex_c5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelStalkNormalNoetherianFractionRingStatement
import Definitions.hex_dd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemLamOfExactClassSumsStatement
import Definitions.hex_05.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemFourOfGaloisClassSumsStatement
import Definitions.hex_e2.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemFourRescaleApproximatedUnitsStatement
import Definitions.hex_c6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemIndexZeroCoefficientApproxStatement
import Definitions.hex_65.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaTermsOfMulIndexZeroTermEqOneStatement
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
namespace GlobalTheory.USep
end GlobalTheory.USep


