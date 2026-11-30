-- Prove2me | solution 1 for lintegral_ofReal_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:10.638444+00:00
-- url     : https://prove2.me/submissions/5251a596-4e57-4832-ad40-c1a3a9824aed

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {F : ℂ → ℝ} (hF : ∀ z, 0 ≤ F z) (hFi : IntegrableOn F (ball 0 1))
    (hF0 : ∀ z ∉ ball (0 : ℂ) 1, F z = 0) :
    ∫⁻ z, ENNReal.ofReal (F z) = ENNReal.ofReal (∫ z in ball (0 : ℂ) 1, F z) := by
  rw [ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hF)]
  refine (setLIntegral_eq_of_support_subset fun z hz => ?_).symm
  by_contra h
  exact hz (by simp [hF0 z h])
