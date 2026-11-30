-- Prove2me | solution 1 for PI.AmpOrbQuot.lint_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:23:31.589877+00:00
-- url     : https://prove2.me/submissions/aa113baf-feca-4c69-815a-5ca81ca24158

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_cb.hex_04.Thm_PI_AmpOrbQuot_measurable_nInv_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
variable {g μR K}
namespace PI.AmpOrbQuot
theorem _root_.solution (y : PairSp k r) (hK : ∀ m, IsClosed (K m)) (m : ℕ) :
    ∫⁻ a, (K m).indicator (1 : Mt k r → ℝ≥0∞) (nInv g a y) ∂μR = Phi g μR K m y := by
  have hs : MeasurableSet ((fun a : Mt k r => nInv g a y) ⁻¹' K m) :=
    measurable_nInv_left y (hK m).measurableSet
  show _ = μR ((fun a : Mt k r => nInv g a y) ⁻¹' K m)
  rw [← lintegral_indicator_one hs]
  rfl
end PI.AmpOrbQuot
