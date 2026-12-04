-- Prove2me | solution 1 for GlobalTheory.PartialTraceGain.pow_apply_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:14:40.779003+00:00
-- url     : https://prove2.me/submissions/99008332-dab1-4cb7-a4d7-22426e58df19

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLeStatement
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGeomSumGaloisLeStatement
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPartialTraceGeometricLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PartialTraceGain
namespace GlobalTheory.PartialTraceGain
theorem _root_.solution {l : ℕ} [Fact l.Prime] (σ : GQ l) {y : Om l} (hy : σ y = y) (i : ℕ) :
    (σ ^ i) y = y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    change (σ ^ i) (σ y) = y
    rw [hy, ih]
end GlobalTheory.PartialTraceGain
