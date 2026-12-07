-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_clock_finite_on_compact_windows
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:21:21.547491+00:00
-- url     : https://prove2.me/submissions/1c05d82f-7a39-494e-8680-6ea9d10dc10b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hX : Measurable (fun z : Time × Ω => X z.1 z.2))
    (B : Mass) (hB : B ≠ ⊤)
    (hMom : ∀ t : Time, 0 < t → (∫⁻ w, Clock.positiveReciprocal (X t w) ∂Q) ≤ B) :
    ∀ᵐ w ∂Q, ∀ t : Time, Clock.reciprocal X w t ≠ ⊤ := by
  let F (z : ℝ × Ω) := Clock.positiveReciprocal (X z.1.toNNReal z.2)
  have hP : Measurable Clock.positiveReciprocal :=
    Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp measurable_inv) measurable_const
  have hm : Measurable F :=
    hP.comp (hX.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hA (t : Time) : ∀ᵐ w ∂Q, Clock.reciprocal X w t ≠ ⊤ := by
    let V : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
    letI : IsFiniteMeasure V := ⟨by
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    let g (w : Ω) := ∫⁻ r, F (r,w) ∂V
    have hg : Measurable g := hm.lintegral_prod_left'
    have hF : (∫⁻ w, g w ∂Q) ≠ ⊤ := by
      change (∫⁻ w, ∫⁻ r, F (r,w) ∂V ∂Q) ≠ ⊤
      rw [← lintegral_lintegral_swap (μ := V) (ν := Q) (f := fun r w => F (r,w)) hm.aemeasurable]
      apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (measure_ne_top V univ))
      rw [← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      have hp : 0 < Real.toNNReal r := Real.toNNReal_pos.mpr hr.1
      exact hMom _ hp
    have H := ae_lt_top' hg.aemeasurable hF
    filter_upwards [H] with w hw
    change (∫⁻ r in Icc (0 : ℝ) (t : ℝ), F (r,w)) ≠ ⊤
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
    exact hw.ne
  have hI : ∀ᵐ w ∂Q, ∀ n : ℕ, Clock.reciprocal X w (n : Time) ≠ ⊤ :=
    ae_all_iff.mpr (fun n => hA (n : Time))
  filter_upwards [hI] with w hw
  intro t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  apply ne_top_of_le_ne_top (hw n)
  exact lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hn))
