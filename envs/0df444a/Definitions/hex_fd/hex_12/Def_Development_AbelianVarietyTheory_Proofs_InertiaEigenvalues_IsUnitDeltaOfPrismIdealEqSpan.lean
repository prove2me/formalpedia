-- Prove2me | Definitions.hex_fd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpan
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:15.879276+00:00
-- url     : https://prove2.me/theorems/fd124b66-11d1-5c57-8269-ea1a9d008c59
-- title:
--   Is Unit Delta Of Prism Ideal Eq Span
-- statement:
--   Definitions and structural lemmas for Is Unit Delta Of Prism Ideal Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDeltaOfPrismIdealEqSpan.lean

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaMemIdealPowOfMemPowSuccStatement
import Definitions.hex_10.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNotMemSqAndDeltaNotMemStatement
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


