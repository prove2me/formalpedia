-- Prove2me | solution 3 for PI.WUN.J_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:05.940814+00:00
-- url     : https://prove2.me/submissions/f7f7c939-4693-4354-94ff-c2f0e0247dc4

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold L.J; try unfold bInt; try unfold bMeas; first | rfl | omega | ring | norm_num | simp_all | grind)
