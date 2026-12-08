-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.lower_exit_esscher_payoff_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:54:34.582701+00:00
-- url     : https://prove2.me/submissions/383ccc72-015d-481b-88ad-1c7dfead39d7

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ x : ℝ)
    (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hτ : Measurable (fun w => (Kyprianou.Ch08.tauMinus X (-x) w : ℝ≥0∞))) :
    Measurable (Kyprianou.Ch08.StageB.downEsscherPayoff X q θ x) := by
  let T (w : Ω) : ℝ≥0∞ := Kyprianou.Ch08.tauMinus X (-x) w
  have ht : Measurable (fun w => (T w).toNNReal) := ENNReal.measurable_toNNReal.comp hτ
  have htime : Measurable (fun w => ((T w).toNNReal : ℝ)) :=
    measurable_coe_nnreal_real.comp ht
  have hvalue : Measurable (fun w => X (T w).toNNReal w) :=
    hX.comp (ht.prodMk measurable_id)
  have he : Measurable (fun w => if T w = ⊤ then 0 else
        Real.exp (-q * ((T w).toNNReal : ℝ) + θ * (X (T w).toNNReal w + x))) :=
    Measurable.ite (hτ (measurableSet_singleton _)) measurable_const
      (Real.continuous_exp.measurable.comp
        ((htime.const_mul (-q)).add ((hvalue.add_const x).const_mul θ)))
  have H : Kyprianou.Ch08.StageB.downEsscherPayoff X q θ x =
      (fun w => if T w = ⊤ then 0 else
        Real.exp (-q * ((T w).toNNReal : ℝ) + θ * (X (T w).toNNReal w + x))) := by
    funext w
    unfold Kyprianou.Ch08.StageB.downEsscherPayoff
    change (match T w with
      | ⊤ => 0
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + θ * (X t w + x))) = _
    cases (T w) using ENNReal.recTopCoe with
    | top => rfl
    | coe t => simp
  rw [H]
  exact he
