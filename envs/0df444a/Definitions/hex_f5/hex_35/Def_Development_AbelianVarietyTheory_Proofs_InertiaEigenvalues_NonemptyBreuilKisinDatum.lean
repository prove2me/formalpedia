-- Prove2me | Definitions.hex_f5.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinDatum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinDatum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:42:49.910178+00:00
-- url     : https://prove2.me/theorems/f535183e-30ae-512c-9173-562151d095ab
-- title:
--   Nonempty Breuil Kisin Datum
-- statement:
--   Definitions and structural lemmas for Nonempty Breuil Kisin Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyBreuilKisinDatum.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingOfIntegersFiniteExtIsDVRFiniteUnitIffStatement
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittResidueFieldInRingOfIntegersStatement
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserEisensteinNotInXPowStatement
import Definitions.hex_d8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinQuotientEisensteinEquivStatement
import Definitions.hex_14.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinDistinguishedPowerSeriesAdicCompleteStatement
import Definitions.hex_40.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinEvalTeichmullerTiltStatement
import Definitions.hex_97.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqKerThetaOfDistinguishedAinfStatement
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
namespace GlobalTheory.BSP
end GlobalTheory.BSP


