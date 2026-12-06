-- Prove2me | Definitions.hex_47.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NullPowerSeriesOfNullAinfMul
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NullPowerSeriesOfNullAinfMul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T18:58:33.996015+00:00
-- url     : https://prove2.me/theorems/4729fa11-520f-5dc9-861d-3616cb519ee3
-- title:
--   Null Power Series Of Null Ainf Mul
-- statement:
--   Definitions and structural lemmas for Null Power Series Of Null Ainf Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NullPowerSeriesOfNullAinfMul.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_84.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfUnitBoundedTeichmullerFlatDenominatorsStatement
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMemIdealPowOfXPowMulMemStatement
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
namespace GlobalTheory.NullOverS
end GlobalTheory.NullOverS


