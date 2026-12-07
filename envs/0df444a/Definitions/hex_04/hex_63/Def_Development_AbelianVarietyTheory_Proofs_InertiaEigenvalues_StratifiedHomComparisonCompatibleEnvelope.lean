-- Prove2me | Definitions.hex_04.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedHomComparisonCompatibleEnvelope
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedHomComparisonCompatibleEnvelope
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:10.548955+00:00
-- url     : https://prove2.me/theorems/0463c047-a17c-5c58-8ba6-37684d5c7843
-- title:
--   Stratified Hom Comparison Compatible Envelope
-- statement:
--   Definitions and structural lemmas for Stratified Hom Comparison Compatible Envelope, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedHomComparisonCompatibleEnvelope.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_27.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixPhiEquationToFamilyEquationStatement
import Definitions.hex_98.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedHomDefectFrobeniusEquationStatement
import Definitions.hex_54.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopeFrobeniusSolutionsPowDvdStatement
import Definitions.hex_19.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinTwoHomsERegularAssociatedStatement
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


