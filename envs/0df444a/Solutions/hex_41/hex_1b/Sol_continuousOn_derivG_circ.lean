-- Prove2me | solution 1 for continuousOn_derivG_circ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:18:56.870826+00:00
-- url     : https://prove2.me/submissions/11d51a00-4faf-4bca-9980-71a6ae89d0ba

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun p : ℝ × ℝ => deriv G ((p.1 : ℂ) * exp (p.2 * I))) (Icc 0 b ×ˢ univ) := by
  have hdF : ContinuousOn (deriv G) (ball 0 1) := (hG.deriv isOpen_ball).continuousOn
  have hγ : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I) := by fun_prop
  refine hdF.comp hγ.continuousOn fun p hp => ?_
  exact circ_mem_ball ⟨hp.1.1, lt_of_le_of_lt hp.1.2 hb⟩ p.2
