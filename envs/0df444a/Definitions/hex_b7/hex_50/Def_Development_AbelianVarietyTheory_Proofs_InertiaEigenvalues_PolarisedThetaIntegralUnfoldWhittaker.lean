-- Prove2me | Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarisedThetaIntegralUnfoldWhittaker
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarisedThetaIntegralUnfoldWhittaker
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:56:51.45974+00:00
-- url     : https://prove2.me/theorems/b7509330-e61a-5629-b249-b02a9e8ae5a1
-- title:
--   Polarised Theta Integral Unfold Whittaker
-- statement:
--   Definitions and structural lemmas for Polarised Theta Integral Unfold Whittaker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolarisedThetaIntegralUnfoldWhittaker.lean

import Mathlib
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_4a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WtOfLastRowOfDetPow
import Definitions.hex_50.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolic
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_a9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergThetaIntegralUnfoldMirabolicStatement
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidSpanContinuousAutomorphicCuspidalStatement
import Definitions.hex_ec.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArchTranslatedSqrtWeightedFunGoodMirabolicTopStatement
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalWhittakerCoeffEqIteratedColumnTransformStatement
import Definitions.hex_55.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowCongruenceDetWeightMeasurableInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.RSJ
open scoped ENNReal NNReal ComplexConjugate
namespace GlobalTheory.ZUnf
open GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}
end GlobalTheory.ZUnf
namespace GlobalTheory.ZUnf
open GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}
end GlobalTheory.ZUnf
namespace GlobalTheory.ZUnf
open GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}
end GlobalTheory.ZUnf
namespace GlobalTheory.ZUnf
open GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
end GlobalTheory.ZUnf


