-- Prove2me | solution 1 for DeGiorgi.volumeReal_ball_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:11:44.151262+00:00
-- url     : https://prove2.me/submissions/334bb87b-f798-4c86-bbdf-16a691d11e85

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = r ^ d * volume.real (Metric.ball (0 : E) 1) := by
  by_cases hd : d = 0
  · subst hd
    have hballx : Metric.ball x r = Set.univ := by
      ext y
      have hyx : y = x := Subsingleton.elim _ _
      simp [Metric.mem_ball, hyx, hr]
    have hball0 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext y
      have hy0 : y = (0 : EuclideanSpace ℝ (Fin 0)) := Subsingleton.elim _ _
      simp [Metric.mem_ball, hy0]
    rw [hballx, hball0]
    simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) <| by
      simpa [finrank_euclideanSpace] using hdpos
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball (μ := volume) x r,
      Measure.addHaar_real_closedBall (μ := volume) x hr.le]
    simp [finrank_euclideanSpace]
end DeGiorgi
