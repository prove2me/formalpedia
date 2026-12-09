-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_clipped_discounted_dividends_limit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:01:28.66032+00:00
-- url     : https://prove2.me/submissions/2ed7b683-f4d9-48d4-9de9-ea6e1350f16d

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hM : ∀ n : ℕ, AEMeasurable (fun ω =>
      ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)) P) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω) ∂P)
      atTop (𝓝 (dividendValue X q x D)) := by
  unfold dividendValue
  have hmono : ∀ ω, Monotone (fun n : ℕ => ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)) := by
    intro ω m n hmn
    apply lintegral_mono_set
    exact inter_subset_inter_right _ (Iic_subset_Iic.2 (by exact_mod_cast hmn))
  refine lintegral_tendsto_of_tendsto_of_monotone hM (Eventually.of_forall hmono)
    (Eventually.of_forall fun ω => ?_)
  have hU : (⋃ n : ℕ, paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ)) =
      paymentTimes (ruinTime X x D ω) := by
    rw [← inter_iUnion]
    have : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
      apply eq_univ_of_forall; intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨n, hn⟩
    rw [this, inter_univ]
  have hd : Directed (· ⊆ ·) (fun n : ℕ => paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ)) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩ <;>
      exact inter_subset_inter_right _ (Iic_subset_Iic.2 (by exact_mod_cast (by omega)))
  have hS := setLIntegral_iUnion_of_directed (μ := dividendMeasure D ω)
    (fun t => ENNReal.ofReal (Real.exp (-(q*t)))) hd
  rw [hU] at hS
  rw [hS]
  exact tendsto_atTop_iSup (hmono ω)
