-- Prove2me | solution 2 for GlobalTheory.SUWt.norm_exp_I
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:08.121413+00:00
-- url     : https://prove2.me/submissions/065cd798-cadb-4629-8b16-7f9ad3c2770b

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
theorem solution (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
