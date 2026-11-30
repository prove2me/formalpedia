-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CountableTailCoverV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:19:25.520942+00:00
-- url     : https://prove2.me/submissions/e6e97397-4df0-417b-bb90-27764271be96

import Theorems.hex_cf.hex_55.Thm_Kyprianou_Ch04_exercise45BandCutoffRightAEV1
import Theorems.hex_59.hex_6e.Thm_Kyprianou_Ch04_exercise45RightDenseGridsV1
import Theorems.hex_98.hex_36.Thm_Kyprianou_Ch04_exercise45DeterministicTailCoverV1
import Theorems.hex_5d.hex_59.Thm_Kyprianou_Ch04_exercise45StrictBandRightV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Apply deterministic dense-grid transfer on the simultaneous full-measure set. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal) (δ : ℝ), 0 < δ →
      ∃ (r : ℕ → ℝ) (s : ℕ → NNReal),
      (∀ i, 0 < r i ∧ r i < b) ∧ (∀ j, s j ≤ T) ∧
      (∀ᵐ w ∂P, (∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
        ∃ t ≤ T, δ ≤ |A a t w-A q t w|) →
        ∃ i j : ℕ, δ/4 ≤ |A (r i) (s j) w-A b (s j) w|) := by
  intro A b hb hb1 T δ hδ
  obtain ⟨r,s,hr,hs,hdr,hds⟩ := Kyprianou.Ch04.exercise45RightDenseGridsV1 b hb T
  refine ⟨r,s,hr,hs,?_⟩
  have hc := Kyprianou.Ch04.exercise45BandCutoffRightAEV1 P ν hν N hZero T
  have ht := ae_all_iff.mpr (fun i : ℕ =>
    Kyprianou.Ch04.exercise45StrictBandRightV1 P ν hν N hZero (r i) (hr i).1)
  have hbR := Kyprianou.Ch04.exercise45StrictBandRightV1 P ν hν N hZero b hb
  filter_upwards [hc,ht,hbR] with w hw htw hbw
  exact Kyprianou.Ch04.exercise45DeterministicTailCoverV1 (fun e t => A e t w)
    b δ T hδ r s hdr hds
    (fun a ha hab t ht => hw a ha (hab.trans hb1) t ht)
    (fun i t _ => (htw i t).sub (hbw t))
