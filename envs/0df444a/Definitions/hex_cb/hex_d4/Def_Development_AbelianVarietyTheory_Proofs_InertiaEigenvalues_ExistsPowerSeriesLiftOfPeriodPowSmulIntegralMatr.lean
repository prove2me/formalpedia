-- Prove2me | Definitions.hex_cb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesLiftOfPeriodPowSmulIntegralMatr
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesLiftOfPeriodPowSmulIntegralMatr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:06.283485+00:00
-- url     : https://prove2.me/theorems/cbd4bb42-da9c-59aa-8c45-0aa22e4ccd59
-- title:
--   Exists Power Series Lift Of Period Pow Smul Integral Matr
-- statement:
--   Definitions and structural lemmas for Exists Power Series Lift Of Period Pow Smul Integral Matr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesLiftOfPeriodPowSmulIntegralMatr.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMemSpanCoeffPeriodPowStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_af.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluationStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
namespace GlobalTheory.BSP.KisinFF
end GlobalTheory.BSP.KisinFF


