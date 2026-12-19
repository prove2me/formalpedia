-- Prove2me | solution 1 for KRS2010.main_results
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @doctosil
-- created : 2026-12-19T16:17:23.998397+00:00
-- url     : https://prove2.me/submissions/a4321783-b014-47b8-83f6-7099aaefd877
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
import Theorems.hex_b7.hex_be.Thm_KRS2010_theorem11
import Theorems.hex_4c.hex_37.Thm_KRS2010_theorem12
import Theorems.hex_a2.hex_3f.Thm_KRS2010_theorem13
import Theorems.hex_28.hex_8b.Thm_KRS2010_theorem21
import Theorems.hex_50.hex_33.Thm_KRS2010_lemma22
import Theorems.hex_60.hex_fe.Thm_KRS2010_lemma23
import Theorems.hex_b1.hex_4d.Thm_KRS2010_lemma41
import Theorems.hex_d0.hex_49.Thm_KRS2010_lemma42
import Theorems.hex_c4.hex_b4.Thm_KRS2010_lemma43
import Theorems.hex_37.hex_8c.Thm_KRS2010_examples

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))),
      IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      (MonotoneOn (scaleDeriv W) (Ici (KRS2010.aStar W)) → (∀ x : ℝ, 0 ≤ x →
      KRS2010.admissible X x (barrierStrategy X x (KRS2010.aStar W)) ∧
      KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)) =
        ENNReal.ofReal (barrierValue W (KRS2010.aStar W) x) ∧
      KRS2010.valueFunction X q x =
        KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π),
      IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧ (∀ x : ℝ, 0 ≤ x →
      KRS2010.admissible X x (barrierStrategy X x (KRS2010.aStar W)) ∧
      KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)) =
        ENNReal.ofReal (barrierValue W (KRS2010.aStar W) x) ∧
      KRS2010.valueFunction X q x =
        KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π),
      IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) W ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) (deriv W) ∧
      (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b)
    (htail : KRS2010.LogConvexPositive (KRS2010.tail π)),
      ConcaveOn ℝ (Ioi 0) (KRS2010.tilted W b) ∧
      (b = 0 → q = 0 → ConvexOn ℝ (Ioi 0) (deriv W) ∧
        (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0))) ∧
      ((0 < b ∨ 0 < q) → KRS2010.LogConvexPositive π →
        KRS2010.LogConvexPositive (KRS2010.tail π) ∧
        AntitoneOn (deriv (KRS2010.tilted W b)) (Ioi 0) ∧
        ConvexOn ℝ (Ioi 0) (deriv (KRS2010.tilted W b)) ∧
        IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) W ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) (deriv W) ∧
      (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0)))) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (death : Ω → WithTop ℝ≥0)
    (η d : ℝ) (ν U : Measure ℝ) (φ p : ℝ → ℝ)
    (hKilled : Kyprianou.Ch05.IsKilledSubordinator P Y death η)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet η d ν φ)
    (hLaplace : ∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
      (∫ ω, Real.exp (-θ * Y t ω) ∂P) =
        Real.exp (-(t : ℝ) * (φ θ - η)))
    (hPotential : Kyprianou.Ch05.IsKilledPotential P Y death 0 U)
    (hp : KRS2010.PositiveDensity ν p)
    (hlc : KRS2010.LogConvexPositive p),
      ∃ u : ℝ → ℝ,
      Measurable (fun z : ℝ => if 0 < z then u z else 0) ∧
      (∀ x > (0 : ℝ), 0 ≤ u x) ∧
      U.restrict (Ioi (0 : ℝ)) =
        volume.withDensity (fun z : ℝ => if 0 < z then ENNReal.ofReal (u z) else 0) ∧
      AntitoneOn u (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) u ∧
      (0 < d → ContDiffOn ℝ 1 u (Ioi 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b),
      ∃ η : ℝ, ∃ k : ℝ → ℝ,
      Kyprianou.Ch05.IsKilledLaplaceTriplet η (X.σ^2/2)
        (volume.withDensity (fun x : ℝ =>
          if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0)) k ∧
      ContinuousOn k (Ici 0) ∧
      (∀ θ : ℝ, 0 ≤ θ → (θ-b)*k θ = X.ψ θ - q) ∧
      (0 < b → η = q/b) ∧
      (b = 0 → Tendsto (fun θ : ℝ => X.ψ θ / θ) (𝓝[>] 0) (𝓝 η)) ∧
      (Tendsto (fun θ : ℝ => k θ / θ) atTop (𝓝 (X.σ^2/2))) ∧
      (∀ x > (0 : ℝ), IntegrableOn (KRS2010.ladderDensity π b) (Ioi x) ∧
        KRS2010.tail (KRS2010.ladderDensity π b) x =
          Real.exp (b*x) * ∫ y in Ioi x, Real.exp (-b*y) * KRS2010.tail π y) ∧
      (AntitoneOn π (Ioi 0) → AntitoneOn (KRS2010.ladderDensity π b) (Ioi 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W),
      ∀ a : ℝ, 0 < a →
      ContDiffOn ℝ 1 (barrierValue W a) (Ioi 0) ∧
      (∀ x > (0 : ℝ), X.GeneratorIntegrable (barrierValue W a) x) ∧
      ContinuousOn (X.generator (barrierValue W a)) (Ioo 0 a)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W),
      ∀ a x : ℝ, 0 < x → x < a →
      X.GeneratorIntegrable (barrierValue W a) x ∧
      X.generator (barrierValue W a) x - q * barrierValue W a x = 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W),
      ∀ x > (0 : ℝ), X.GeneratorIntegrable (barrierValue W (KRS2010.aStar W)) x ∧
      X.generator (barrierValue W (KRS2010.aStar W)) x -
        q * barrierValue W (KRS2010.aStar W) x ≤ 0) ∧
  ((∀ l₁ l₂ : ℝ, 0 < l₂ → l₂ < l₁ → l₁ < 2 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) ∧
      AntitoneOn (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (1))) ∧
      (∀ l : ℝ, 0 < l → l < 1 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) ∧
      AntitoneOn (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (1/(1-l))))) :=
  ⟨@KRS2010.theorem11,
   @KRS2010.theorem12,
   @KRS2010.theorem13,
   @KRS2010.theorem21,
   @KRS2010.lemma22,
   @KRS2010.lemma23,
   @KRS2010.lemma41,
   @KRS2010.lemma42,
   @KRS2010.lemma43,
   KRS2010.examples⟩
