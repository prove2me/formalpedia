-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45FiniteTailRectangleBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:16:57.308492+00:00
-- url     : https://prove2.me/submissions/9a83c585-c44d-4be1-b726-046275d649f1

import Theorems.hex_44.hex_40.Thm_Kyprianou_Ch04_exercise45FiniteTailRectangleMartingaleV1
import Theorems.hex_12.hex_54.Thm_Kyprianou_Ch04_rectangularMartingaleProbabilityV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- The rectangular martingale witness and its energy give the finite probability bound. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal) (δ : ℝ), 0 < δ →
      ∀ (r : ℕ → ℝ) (s : ℕ → NNReal) (n : ℕ),
      (∀ i, 0 < r i ∧ r i < b) → (∀ j, s j ≤ T) →
      P {w | ∃ i ≤ n, ∃ j ≤ n, δ ≤ |A (r i) (s j) w-A b (s j) w|} ≤
        ENNReal.ofReal (16 * (T : ℝ) *
          (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal / δ^2) := by
  intro A b hb hb1 T δ hδ r s n hr hs
  obtain ⟨F,G,M,k,l,hF,hG,hrep,hE⟩ :=
    Kyprianou.Ch04.exercise45FiniteTailRectangleMartingaleV1 P ν hν N hZero
      b hb hb1 T r s n hr hs
  have hsub : ∀ᵐ w ∂P, w ∈ {w | ∃ i ≤ n, ∃ j ≤ n,
      δ ≤ |A (r i) (s j) w-A b (s j) w|} →
      w ∈ {w | ∃ i ≤ k, ∃ j ≤ l, δ ≤ |M i j w|} := by
    filter_upwards [hrep] with w hw
    rintro ⟨i,hi,j,hj,h⟩
    obtain ⟨u,hu,v,hv,he⟩ := hw i hi j hj
    exact ⟨u,hu,v,hv,he ▸ h⟩
  refine (measure_mono_ae hsub).trans
    ((Kyprianou.Ch04.rectangularMartingaleProbabilityV1 P F G M k l hF hG δ hδ).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)]
  gcongr
  rw [show 16*(T:ℝ)*(∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal =
    16*((T:ℝ)*(∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal) by ring]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
  norm_num
  gcongr
  simpa [ENNReal.ofReal_mul T.coe_nonneg] using hE
