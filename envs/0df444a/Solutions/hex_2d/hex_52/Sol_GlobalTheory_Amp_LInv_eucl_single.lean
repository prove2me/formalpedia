-- Prove2me | solution 1 for GlobalTheory.Amp.LInv.eucl_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:20:27.50142+00:00
-- url     : https://prove2.me/submissions/8ae0d2d2-d0d5-4223-b3ec-a9d395286850

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LInv
open GlobalTheory.Mom.LowVec
variable {k r : ℕ}
namespace GlobalTheory.Amp.LInv
theorem _root_.solution {N : ℕ} (i : Fin N) (c : ℂ) : eucl (Pi.single i c : Fin N → ℂ) = ‖c‖ := by
  unfold Formalism.MainNotions.S.eucl
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Complex.normSq_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h
end GlobalTheory.Amp.LInv
