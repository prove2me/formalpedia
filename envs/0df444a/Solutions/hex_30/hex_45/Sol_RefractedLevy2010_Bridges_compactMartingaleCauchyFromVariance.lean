-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactMartingaleCauchyFromVariance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:00:41.095821+00:00
-- url     : https://prove2.me/submissions/03ad7f3a-d7f8-41cf-945b-682abe27075f

import Mathlib
import Theorems.hex_4c.hex_6f.Thm_RefractedLevy2010_Bridges_smallMartingaleVarianceUniform
import Theorems.hex_8c.hex_49.Thm_RefractedLevy2010_Bridges_compactCauchyProbabilityDiagonal

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hM : ∀ n, Martingale (M n) 𝓕 P)
    (hR : ∀ n, ∀ᵐ ω ∂P,∀ t : ℝ≥0,ContinuousWithinAt (fun s => M n s ω) (Ici t) t)
    (hI : ∀ n m t, Integrable (fun ω => (M n t ω-M m t ω)^2) P)
    (hVar : ∀ t : ℝ≥0, ∀ e>0,∃ N : ℕ,∀ n≥N,∀ m≥N,
        (∫ ω,(M n t ω-M m t ω)^2 ∂P)<e) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P,∃ L : ℝ≥0 → ℝ,
        (∀ t,Tendsto (fun n => M (φ n) t ω) atTop (𝓝 (L t))) ∧
        ∀ T : ℝ≥0,TendstoUniformlyOn (fun n t => M (φ n) t ω) L atTop (Iic T) := by
  let F (n : ℕ) (ω : Ω) (t : ℝ≥0) := M n t ω
  let S (t : ℝ≥0) : ℕ := ⌈(t:ℝ)⌉₊
  have hP (k : ℕ) (e p : ℝ) (he : 0<e) (hp : 0<p) :
      ∃ N : ℕ, ∀ n≥N,∀ m≥N,
        P {ω | ∃ t, S t≤k ∧ e < dist (F n ω t) (F m ω t)} ≤ ENNReal.ofReal p := by
    by_contra! h
    choose n hn m hm hBad using h
    let D (j : ℕ) (t : ℝ≥0) (ω : Ω) := M (n j) t ω - M (m j) t ω
    have hV (t : ℝ≥0) : Tendsto (fun j => ∫ ω,(D j t ω)^2 ∂P) atTop (𝓝 0) := by
      apply tendsto_order.mpr
      constructor
      · intro a ha
        exact .of_forall fun j => ha.trans_le (integral_nonneg fun _ => sq_nonneg _)
      · intro a ha
        obtain ⟨N,hN⟩ := hVar t a ha
        filter_upwards [eventually_ge_atTop N] with j hj
        exact hN _ (hj.trans (hn j)) _ (hj.trans (hm j))
    have hh := RefractedLevy2010.Bridges.smallMartingaleVarianceUniform P (fun _ => 𝓕) D
      (fun j => (hM (n j)).sub (hM (m j))) (fun j => by
        filter_upwards [hR (n j),hR (m j)] with ω h₁ h₂
        intro t
        exact (h₁ t).sub (h₂ t)) (fun j t => hI _ _ _) hV (k:ℝ≥0) e he
    obtain ⟨j,hj⟩ := ((tendsto_order.mp hh).2 _ (ENNReal.ofReal_pos.mpr hp)).exists
    have H : P {ω | ∃ t, S t≤k ∧ e < dist (F (n j) ω t) (F (m j) ω t)}
        ≤ P {ω | ∃ t : ℝ≥0, t ≤ (k:ℝ≥0) ∧ e < |D j t ω|} := by
      apply measure_mono
      rintro ω ⟨t,ht,hd⟩
      have htk : (t:ℝ) ≤ k := (Nat.le_ceil (t:ℝ)).trans (Nat.cast_le.mpr ht)
      exact ⟨t,by exact_mod_cast htk,by simpa only [D,F,Real.dist_eq] using hd⟩
    exact (hBad j).not_ge (H.trans hj.le)
  obtain ⟨φ,hφ,hL⟩ := RefractedLevy2010.Bridges.compactCauchyProbabilityDiagonal P F S hP
  refine ⟨φ,hφ,hL.mono fun ω ⟨L,hL,hU⟩ => ⟨L,hL,?_⟩⟩
  intro T
  let k := S T
  exact (hU k).mono (fun t ht => Nat.ceil_mono (NNReal.coe_le_coe.mpr ht))
