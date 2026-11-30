-- Prove2me | solution 1 for ExoticMean.linfty_ae_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:36.699302+00:00
-- url     : https://prove2.me/submissions/34cdb536-1ac0-45df-8092-b62d2de92927

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have htop : eLpNorm (⇑f) ∞ μ = eLpNormEssSup (⇑f) μ :=
    eLpNorm_exponent_top
  have hfinite : eLpNormEssSup (⇑f) μ ≠ ∞ := by
    rw [← htop]
    exact Lp.eLpNorm_ne_top f
  filter_upwards [enorm_ae_le_eLpNormEssSup (⇑f) μ] with x hx
  have h := ENNReal.toReal_mono hfinite hx
  simpa only [Lp.norm_def, htop, toReal_enorm] using h
end ExoticMean
