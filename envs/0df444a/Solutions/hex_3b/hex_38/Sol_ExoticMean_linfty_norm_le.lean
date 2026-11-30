-- Prove2me | solution 1 for ExoticMean.linfty_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:17.128754+00:00
-- url     : https://prove2.me/submissions/d5c08655-f160-48c0-846a-127274d962c2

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
    (f : Lp ℝ ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  have htop : eLpNorm (⇑f) ∞ μ = eLpNormEssSup (⇑f) μ :=
    eLpNorm_exponent_top
  rw [Lp.norm_def, htop]
  calc
    (eLpNormEssSup (⇑f) μ).toReal ≤ (ENNReal.ofReal C).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hf)
    _ = C := ENNReal.toReal_ofReal hC
end ExoticMean
