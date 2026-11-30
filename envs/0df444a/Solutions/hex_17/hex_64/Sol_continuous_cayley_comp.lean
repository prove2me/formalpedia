-- Prove2me | solution 1 for continuous_cayley_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:09.48829+00:00
-- url     : https://prove2.me/submissions/7e35ba3e-6832-4c7d-87c1-ff99aedc5d45

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {W : ℝ → F →L[ℂ] F} (hW : Continuous W)
    (hu : ∀ t, IsUnit (1 - W t)) : Continuous fun t => cayley (W t) := by
  have hinv : Continuous fun t => Ring.inverse (1 - W t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨u, hu⟩ := hu t
    exact ContinuousAt.comp (f := fun t => 1 - W t)
      (show ContinuousAt Ring.inverse (1 - W t) from hu ▸ NormedRing.inverse_continuousAt u)
      (show ContinuousAt (fun t : ℝ => (1 : F →L[ℂ] F) - W t) t from
        (continuous_const.sub hW).continuousAt)
  unfold cayley
  exact Continuous.const_smul
    (((continuous_const : Continuous (fun _ : ℝ => (1 : F →L[ℂ] F))).add hW).mul hinv)
    (Complex.I : ℂ)
