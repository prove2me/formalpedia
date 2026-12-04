-- Prove2me | Definitions.hex_d1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMemIdealPowOfXPowMulMem
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMemIdealPowOfXPowMulMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T07:17:21.790496+00:00
-- url     : https://prove2.me/theorems/d107a50f-dedf-5207-a825-c94ce2a57c5c
-- title:
--   Breuil Kisin Mem Ideal Pow Of XPow Mul Mem
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Mem Ideal Pow Of XPow Mul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinMemIdealPowOfXPowMulMem.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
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
noncomputable section
namespace GlobalTheory.BSP.BK
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
end GlobalTheory.BSP.BK


