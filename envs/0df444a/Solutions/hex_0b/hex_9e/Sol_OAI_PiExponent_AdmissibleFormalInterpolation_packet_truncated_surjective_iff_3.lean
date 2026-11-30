-- Prove2me | solution 3 for OAI.PiExponent.AdmissibleFormalInterpolation.packet_truncated_surjective_iff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-16T13:54:50.004998+00:00
-- url     : https://prove2.me/submissions/bd939295-fe15-4a53-9595-897d2c450405

import Theorems.hex_6c.hex_a7.Thm_OAI_PiExponent_AdmissibleFormalInterpolation_truncated_surjective_of_packet_surjective
import Theorems.hex_22.hex_2b.Thm_OAI_PiExponent_AdmissibleFormalInterpolation_packet_surjective_of_truncated_surjective
import Definitions.hex_03.hex_6f.Def_OAI_PiExponent_ApproximationDefinitions
import Definitions.hex_03.hex_bc.Def_OAI_NumberTheory_PiExponent_Approximation_DeterminantContradiction_CoreData
import Definitions.hex_76.hex_46.Def_OAI_PiExponent_AdmissibleFormalInterpolation

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open OAI.PiExponent.AdmissibleFormalInterpolation

theorem solution
    {m : ℕ} (K : ℕ) (w0 v0 theta : ℝ)
    (w : Fin m → ℝ) (H : ℝ) (r : Fin m → ℂ) (T : Fin m → ℕ)
    (hw0 : 0 < w0) (hv0 : 0 < v0) (htheta : 0 < theta)
    (hw : ∀ i, 0 < w i)
    (hT : ∀ i, w i / theta ≤ (T i : ℝ) * v0) :
    Function.Surjective (packetMap K w0 v0 theta w H r) ↔
      Function.Surjective
        (InterpolationMatrix.truncatedLogMatrix K w0 v0 theta w H r T).mulVecLin := by
  constructor
  · intro hpacket
    exact truncated_surjective_of_packet_surjective
      K w0 v0 theta w H r T hw0 hv0 htheta hw hT hpacket
  · intro hmatrix
    exact packet_surjective_of_truncated_surjective
      K w0 v0 theta w H r T hw0 hv0 htheta hw hT hmatrix
