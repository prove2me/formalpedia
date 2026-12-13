-- Prove2me | solution 1 for RefractedLevy2010.Bridges.subtractDeterministicDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:14:57.901161+00:00
-- url     : https://prove2.me/submissions/fee7acd7-9774-4192-bc8a-50cf1e8953c9

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (δ : ℝ) :
    ∃ Y : SpectrallyNegativeLevy P 𝓕,
      (∀ t ω, Y.X t ω = X.X t ω - δ * (t : ℝ)) ∧
      Y.σ = X.σ ∧ Y.ν = X.ν ∧
      (∀ θ, Y.ψ θ = X.ψ θ - δ*θ) ∧ Y.drift = X.drift - δ := by
  let d : ℝ≥0 → ℝ := fun t => δ * (t : ℝ)
  have hd : Continuous d := continuous_const.mul NNReal.continuous_coe
  have hdsub (s t : ℝ≥0) (hst : s ≤ t) : d (t-s) = d t - d s := by
    simp only [d, NNReal.coe_sub hst, mul_sub]
  let Y : SpectrallyNegativeLevy P 𝓕 := {
    X := fun t ω => X.X t ω - d t
    c := X.c - δ
    σ := X.σ
    ν := X.ν
    isProbability := X.isProbability
    σ_nonneg := X.σ_nonneg
    ν_Ici := X.ν_Ici
    ν_integrable := X.ν_integrable
    X_zero := by intro ω; simp [d,X.X_zero]
    rightCont := fun ω t => (X.rightCont ω t).sub hd.continuousWithinAt
    leftLim := by
      intro ω t ht
      obtain ⟨l, hl⟩ := X.leftLim ω t ht
      exact ⟨l-d t, hl.sub hd.continuousWithinAt⟩
    noPosJumps := by
      intro ω t l ht hl
      have H : Tendsto (fun s => X.X s ω) (𝓝[<] t) (𝓝 (l+d t)) := by
        convert hl.add (hd.continuousWithinAt : ContinuousWithinAt d (Iio t) t) using 2
        rename_i s
        ring
      exact sub_le_iff_le_add.mpr (X.noPosJumps ω t (l+d t) ht H)
    adapted := by
      intro t
      exact (X.adapted t).sub measurable_const
    indepIncrements := by
      intro s t hst
      have hcomp : (fun ω => (X.X t ω-d t)-(X.X s ω-d s)) =
          (fun a : ℝ => a - d (t-s)) ∘ (fun ω => X.X t ω - X.X s ω) := by
        funext ω
        simp [hdsub s t hst, Function.comp_def]
        ring
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_left (X.indepIncrements s t hst)
        (MeasurableSpace.comap_mono ((measurable_id.sub measurable_const).comap_le))
    stationaryIncrements := by
      intro s t hst
      have H := (X.stationaryIncrements s t hst).comp
        (show Measurable (fun a : ℝ => a - d (t-s)) from measurable_id.sub measurable_const)
      convert H using 2 <;> simp [Function.comp_apply, hdsub s t hst] <;> ring
    laplace := by
      intro t θ hθ
      have H := X.laplace t θ hθ
      have he : (fun ω => Real.exp (θ*(X.X t ω-d t))) =
          fun ω => Real.exp (-(θ*d t)) * Real.exp (θ*X.X t ω) := by
        funext ω
        rw [show θ*(X.X t ω-d t) = -(θ*d t)+θ*X.X t ω by ring, Real.exp_add]
      rw [he]
      refine ⟨H.1.const_mul _, ?_⟩
      rw [integral_const_mul, H.2, ← Real.exp_add]
      congr 1
      dsimp [laplaceExponent,d]
      ring }
  refine ⟨Y, fun _ _ => rfl, rfl, rfl, ?_, ?_⟩
  · intro θ
    dsimp [Y, SpectrallyNegativeLevy.ψ, laplaceExponent]
    ring
  · dsimp [Y, SpectrallyNegativeLevy.drift]
    ring
