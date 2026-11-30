-- Prove2me | solution 1 for GlobalTheory.SUWt.dgm_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:58:44.253397+00:00
-- url     : https://prove2.me/submissions/0c9e1256-73be-41b4-b82c-48b6614acf2c

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
namespace GlobalTheory.SUWt
theorem _root_.solution (θ : Fin n → ℝ) : (dgm θ).det = Complex.exp (((∑ a, θ a : ℝ) : ℂ) * Complex.I) := by
  rw [Matrix.det_diagonal, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
end GlobalTheory.SUWt
