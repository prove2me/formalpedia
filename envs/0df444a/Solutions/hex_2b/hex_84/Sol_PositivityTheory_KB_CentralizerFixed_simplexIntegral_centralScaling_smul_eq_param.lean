-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.simplexIntegral_centralScaling_smul_eq_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:52:30.219872+00:00
-- url     : https://prove2.me/submissions/2d8daad0-10ad-4c35-bd9c-f4785634f4de

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
import Theorems.hex_11.hex_df.Thm_PositivityTheory_KB_CentralizerFixed_intS_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (y : Fin (q + 1) → Pos L N) (τ : ℝ) : intP ω (fun j => (sc (τ • v) : Gp L N) • y j) =
    ∫ t in Smp q, pb (sc (τ • v)) ω ((y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1))
      (fun j => (y j.succ).1 - (y 0).1) := by
  show intS ω (fun j => actL (sc (τ • v) : Gp L N) (y j).1) = _
  rw [intS_lin]
  rfl
end PositivityTheory.KB.CentralizerFixed
