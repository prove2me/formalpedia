-- Prove2me | solution 1 for GlobalTheory.SmChart.contDiff_oneProd_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:10.613129+00:00
-- url     : https://prove2.me/submissions/99bb469c-f8ad-4339-ad7f-2270e6dc2ed0

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
import Theorems.hex_ff.hex_ed.Thm_GlobalTheory_SmChart_contDiff_oneProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.SmChart
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.SmChart
theorem _root_.solution {d : ℕ} (Y : Fin d → Matrix (Fin n) (Fin n) ℂ) : ContDiff ℝ ∞ (oneProd Y) :=
  @ContDiff.comp ℝ (Fin d → ℝ) (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) _ _ _
    Matrix.linftyOpNormedAddCommGroup (Matrix.linftyOpNormedSpace (R := ℝ)) _ _ ∞ idOp' (oneProd Y)
    (@ContinuousLinearMap.contDiff ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) _
      Matrix.linftyOpNormedAddCommGroup (Matrix.linftyOpNormedSpace (R := ℝ)) _ _ ∞ idOp')
    (contDiff_oneProd Y)
end GlobalTheory.SmChart
