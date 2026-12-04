-- Prove2me | Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvaluationConvergentSeriesBcris
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvaluationConvergentSeriesBcris
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:39.552718+00:00
-- url     : https://prove2.me/theorems/abe57068-617e-53bd-8895-03c3c4838b12
-- title:
--   Exists Evaluation Convergent Series Bcris
-- statement:
--   Definitions and structural lemmas for Exists Evaluation Convergent Series Bcris, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEvaluationConvergentSeriesBcris.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_93.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNorm
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_32.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductMapTensorAinfToBcrisWachInclusionConstantStatement
import Definitions.hex_77.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionLayerIoCommutesFrobeniusGaloisStatement
import Definitions.hex_61.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolynomialTeichmullerRootTaylorModFilStatement
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcrisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.BanachEval
open PowerSeries Filter GlobalTheory.HWL.Disc
section Letters
variable {O N : Type} [CommRing O] [CommRing N] {n : ℕ} [NeZero n] (f : LetA O n →+* N)
end Letters
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.HWL.BanachEval


