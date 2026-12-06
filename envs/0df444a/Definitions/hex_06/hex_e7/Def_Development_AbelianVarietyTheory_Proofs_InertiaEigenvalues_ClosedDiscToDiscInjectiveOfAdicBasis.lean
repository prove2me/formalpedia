-- Prove2me | Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasis
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:09:21.733346+00:00
-- url     : https://prove2.me/theorems/06e75208-3c99-55b4-955b-d5e088140e83
-- title:
--   Closed Disc To Disc Injective Of Adic Basis
-- statement:
--   Definitions and structural lemmas for Closed Disc To Disc Injective Of Adic Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClosedDiscToDiscInjectiveOfAdicBasis.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFreeStatement
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBreuilKisinIdealPowOfNormLeStatement
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_c1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinClosedDiscRestrictInjectiveStatement
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdIffDvdCoeffBreuilKisinStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopologicalBasisBasicFactsStatement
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


