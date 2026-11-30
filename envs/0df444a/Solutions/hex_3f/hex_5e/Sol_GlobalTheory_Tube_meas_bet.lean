-- Prove2me | solution 1 for GlobalTheory.Tube.meas_bet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:24.86791+00:00
-- url     : https://prove2.me/submissions/33c8cc34-8e1d-478b-acf8-7e6a6b0a1196

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp
import Theorems.hex_74.hex_f0.Thm_GlobalTheory_Tube_meas_ph
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_Tube_meas_row
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (j : Fin k) : Measurable fun g : PI.MtM (k + 1) => bet (Matrix.of g) j :=
  (Complex.continuous_conj.measurable.comp meas_ph).mul (meas_row j)
end GlobalTheory.Tube
