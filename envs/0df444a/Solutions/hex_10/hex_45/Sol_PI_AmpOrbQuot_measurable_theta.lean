-- Prove2me | solution 1 for PI.AmpOrbQuot.measurable_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:35:07.19917+00:00
-- url     : https://prove2.me/submissions/2d17d2f4-6f31-45ef-9905-6750a0e74300

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_79.hex_90.Thm_PI_AmpOrbQuot_measurable_Phi
import Theorems.hex_ee.hex_e0.Thm_PI_AmpOrbQuot_measurable_Eset
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
namespace PI.AmpOrbQuot
theorem _root_.solution [SFinite μR] (hK : ∀ m, IsClosed (K m)) : Measurable (theta g μR K) := by
  refine Measurable.ennreal_tsum (fun m => ?_)
  refine Measurable.indicator ?_ (measurable_Eset g μR K hK m)
  refine Measurable.mul ?_ (by first | exact (measurable_Phi g μR K hK m).inv | exact measurable_inv.comp (measurable_Phi g μR K hK m))
  exact (measurable_one.indicator (hK m).measurableSet).comp measurable_fst.snd
end PI.AmpOrbQuot
