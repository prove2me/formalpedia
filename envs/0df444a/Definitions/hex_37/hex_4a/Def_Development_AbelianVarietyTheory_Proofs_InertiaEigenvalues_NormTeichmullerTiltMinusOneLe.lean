-- Prove2me | Definitions.hex_37.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTeichmullerTiltMinusOneLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTeichmullerTiltMinusOneLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T23:23:28.251669+00:00
-- url     : https://prove2.me/theorems/374a6034-d35f-52d3-93b7-2fd6b03add00
-- title:
--   Norm Teichmuller Tilt Minus One Le
-- statement:
--   Definitions and structural lemmas for Norm Teichmuller Tilt Minus One Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormTeichmullerTiltMinusOneLe.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBoundsStatement
import Definitions.hex_79.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.BK
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
end GlobalTheory.BSP.BK


