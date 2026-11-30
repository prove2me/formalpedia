-- Prove2me | solution 1 for PI.AmpOrbQuot.Eset_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:44:12.538871+00:00
-- url     : https://prove2.me/submissions/c7e4e7dc-3abb-44c8-9627-d4af7d8b5705

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet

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
theorem _root_.solution {m j : ℕ} {y : PairSp k r} (hm : y ∈ Eset g μR K m) (hj : y ∈ Eset g μR K j) : m = j := by
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨hj1, hj2⟩ := hj
  rcases lt_trichotomy m j with h | h | h
  · exact absurd (hj2 m h) hm1
  · exact h
  · exact absurd (hm2 j h) hj1
end PI.AmpOrbQuot
