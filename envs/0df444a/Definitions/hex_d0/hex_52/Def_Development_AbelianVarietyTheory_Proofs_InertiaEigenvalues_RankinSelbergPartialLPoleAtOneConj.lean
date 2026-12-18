-- Prove2me | Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConj
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:08:12.105816+00:00
-- url     : https://prove2.me/theorems/d052624a-1202-57d3-8a9b-d560914797db
-- title:
--   Rankin Selberg Partial LPole At One Conj
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Partial LPole At One Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergPartialLPoleAtOneConj.lean

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_05.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergThetaIntegralPoleRapidKernelSpanStatement
import Definitions.hex_f7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedThetaIntegralEqMulSchurEulerProductStatement
import Definitions.hex_34.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProducStatement
import Definitions.hex_af.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableCompInfGLProd
import Definitions.hex_82.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MspanLeBddForms
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup
  Formalism.L2.Host GlobalTheory.JSW
open scoped ENNReal nonZeroDivisors ComplexConjugate
noncomputable section
namespace GlobalTheory.RSPole
end GlobalTheory.RSPole


