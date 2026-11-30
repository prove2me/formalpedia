-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.SqZero.symm2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:05:02.089297+00:00
-- url     : https://prove2.me/submissions/4fe4ddee-8601-42f9-b479-fccfad6dd67f

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise GlobalTheory.TorsionForm.Fibrewise.SqZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (ψ : E → ℂ) (b : E) (hψ : ContDiff ℝ 2 ψ)
include hψ
namespace GlobalTheory.TorsionForm.Fibrewise.SqZero
theorem _root_.solution (v w : E) : fderiv ℝ (fderiv ℝ ψ) b v w = fderiv ℝ (fderiv ℝ ψ) b w v :=
  hψ.contDiffAt.isSymmSndFDerivAt (by simp) v w
end GlobalTheory.TorsionForm.Fibrewise.SqZero
