-- Prove2me | solution 2 for PI.WUN.J_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:20.246484+00:00
-- url     : https://prove2.me/submissions/413d644d-90bc-4756-91f3-a2128aba999c

import Definitions.hex_a4.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_UnitNorm
import Definitions.hex_a4.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnitNormAllOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open PI PI.WUN
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.UnitNorm
theorem solution {k r : ℕ} (L : LocBessel k r) (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (g : Mx k r) :
    L.J F g = ∫ x, bInt L F g x ∂(bMeas L) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
