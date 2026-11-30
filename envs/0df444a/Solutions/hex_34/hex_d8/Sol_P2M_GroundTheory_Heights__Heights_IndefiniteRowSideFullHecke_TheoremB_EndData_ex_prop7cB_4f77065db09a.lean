-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_EndData_ex_prop7cB_4f77065db09a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:30.194975+00:00
-- url     : https://prove2.me/submissions/a5adfe5b-3899-4de9-b6af-095d63265a0f

import Mathlib
import Definitions.hex_f3.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ExampleLimitPolynomialHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
open Shape
open EndData HostPrimes LimitData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
namespace EndData
theorem _root_.solution (r0 : ℝ) : EndData.ex.Prop7cB r0 1 := by
  intro A0 hA
  have h0 : EndData.ex.aB ⌊(1 : ℝ)⌋₊ = fun _ => 0 := by
    funext B
    simp [EndData.aB, EndData.goodIoc, EndData.ex]
  rw [h0] at hA
  have : A0 = 0 := tendsto_nhds_unique hA tendsto_const_nhds
  subst this
  have : (0 : ℝ) ≤ Real.log 1 := by simp
  have : (0 : ℝ) ≤ |r0| := abs_nonneg _
  linarith
end EndData
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
