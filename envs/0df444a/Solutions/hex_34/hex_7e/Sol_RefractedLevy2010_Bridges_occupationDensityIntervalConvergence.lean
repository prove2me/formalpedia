-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationDensityIntervalConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:34.906325+00:00
-- url     : https://prove2.me/submissions/b4f49e11-261a-4815-8097-a2fea2875d6e

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (q l u : ℝ) (F : ℝ → ℝ) (Fn : ℕ → ℝ → ℝ)
    (hD : ∀ n, HasDensity P (Un n) q (fun _ => ⊤) (Fn n))
    (hLim : ∀ y, Tendsto (fun n => Fn n y) atTop (𝓝 (F y)))
    (B : ℝ) (hB : ∀ᶠ n in atTop, ∀ y ∈ Icc l u, Fn n y ≤ B) :
    Tendsto (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u))
      atTop (𝓝 (∫⁻ y in Icc l u, ENNReal.ofReal (F y))) := by
  have hd (n : ℕ) := (hD n).2.2 (Icc l u) measurableSet_Icc
  simp_rw [hd]
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal B)
  · exact Eventually.of_forall fun n => (hD n).1.ennreal_ofReal
  · filter_upwards [hB] with n hn
    exact (ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun y hy =>
      ENNReal.ofReal_le_ofReal (hn y hy)
  · rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top).ne
  · exact Eventually.of_forall fun y =>
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLim y)
