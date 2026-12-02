-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.exists_tangent_normal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:20:49.009142+00:00
-- url     : https://prove2.me/submissions/de30ad1c-6fae-43b3-bf11-30b63504a6bb

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z : Ambient d} (hz : z ∈ frontier problem.domain) :
    ∃ n : Ambient d, ‖n‖ = 1 ∧
      ball (z + problem.ballRadius • n) problem.ballRadius ⊆ problem.domain ∧
      ball (z - problem.ballRadius • n) problem.ballRadius ⊆ problem.domainᶜ := by
  obtain ⟨hr, hballs⟩ := problem.twoSidedBallCondition
  obtain ⟨⟨xIn, hxInDist, hxIn⟩, ⟨xOut, hxOutDist, hxOut⟩⟩ := hballs z hz
  have hdisj : Disjoint (ball xIn problem.ballRadius) (ball xOut problem.ballRadius) := by
    refine Set.disjoint_left.2 ?_
    intro y hyIn hyOut
    exact (hxOut hyOut) (hxIn hyIn)
  have hsep : problem.ballRadius + problem.ballRadius ≤ dist xIn xOut :=
    (disjoint_ball_ball_iff hr hr).mp hdisj
  have htriangle : dist xIn xOut ≤ problem.ballRadius + problem.ballRadius := by
    calc
      dist xIn xOut ≤ dist xIn z + dist z xOut := dist_triangle _ _ _
      _ = problem.ballRadius + problem.ballRadius := by rw [hxInDist, dist_comm z, hxOutDist]
  have hcentersDist : dist xIn xOut = problem.ballRadius + problem.ballRadius :=
    le_antisymm htriangle hsep
  have hInNorm : ‖xIn - z‖ = problem.ballRadius := by
    simpa [dist_eq_norm] using hxInDist
  have hOutNorm : ‖z - xOut‖ = problem.ballRadius := by
    simpa [dist_eq_norm, norm_sub_rev] using hxOutDist
  have hsumNorm : ‖(xIn - z) + (z - xOut)‖ =
      ‖xIn - z‖ + ‖z - xOut‖ := by
    rw [hInNorm, hOutNorm]
    simpa [dist_eq_norm] using hcentersDist
  have hcenters : xIn - z = z - xOut := by
    have hsmul := (norm_add_eq_iff_real.mp hsumNorm)
    rw [hInNorm, hOutNorm] at hsmul
    exact smul_right_injective (Ambient d) hr.ne' hsmul
  let n : Ambient d := problem.ballRadius⁻¹ • (xIn - z)
  have hn : ‖n‖ = 1 := by
    simp [n, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hInNorm, hr.ne']
  have hxInCenter : z + problem.ballRadius • n = xIn := by
    simp [n, smul_smul, hr.ne']
  have hxOutCenter : z - problem.ballRadius • n = xOut := by
    rw [show problem.ballRadius • n = xIn - z by
      simp [n, smul_smul, hr.ne']]
    rw [hcenters]
    abel
  exact ⟨n, hn, by simpa only [hxInCenter] using hxIn,
    by simpa only [hxOutCenter] using hxOut⟩
end MathLeanVanishingHorizonBoundaryReg.Internal
