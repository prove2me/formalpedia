-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameLowSourceSaddleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:58:14.470902+00:00
-- url     : https://prove2.me/submissions/65c60efb-41be-42d8-a4a5-43eeda3fb8b2

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_3e.hex_0c.Thm_Kyprianou_Ch09_B1_sourceRussianGamePremiumAndAllStopsV1
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_55.hex_81.Thm_Kyprianou_Ch09_B1_sourceRussianGameDrawdownNonnegativeV1
import Theorems.hex_99.hex_9f.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowStoppedValuesV1
import Theorems.hex_1a.hex_b1.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowFromStoppedV1
import Theorems.hex_27.hex_15.Thm_Kyprianou_Ch09_B1_sourceRussianGameSettlementAndOrderV1
import Theorems.hex_b6.hex_ac.Thm_Kyprianou_Ch09_B1_sourceRussianGameRewardIntegrableV1
import Theorems.hex_45.hex_51.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedStateLawV1
import Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
import Theorems.hex_e3.hex_05.Thm_Kyprianou_Ch09_B1_sourceFirstDrawdownContactBVV1
import Theorems.hex_d1.hex_30.Thm_Kyprianou_Ch09_Games_russianGameEnvelopeAndTerminalDecayV1
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Complete low-penalty verification on the actual source, using the
arbitrary-barrier Wiener-Hopf resolvent and bounded Esscher sampling. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (q x z φ c δ : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hψ : 0 < ψ 1) (hq : ψ 1 < q) (hx : 0 ≤ x) (hz : 0 ≤ z) (hφ : 1 < φ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hW : IsScale ψ q W)
    (hTilt : MonotoneOn (fun y => Real.exp (-φ*y)*W y) (Ici 0))
    (hPen : scaleZ q W z = 1 + δ)
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hτs : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z))
    (σs : Ω → WithTop ℝ≥0) (hσs : AdmissibleStop F σs)
    (hFrozen : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σs w →
      max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x)
    (hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs w = ↑t →
      max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w = 0) :
    let v := fun a => Real.exp a * scaleZ q W (z-a)
    let u := fun a => v a + Real.exp ((1-φ)*a)*c
    (∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
      ENNReal.ofReal (u a)) →
    (∀ (τ : Ω → WithTop ℝ≥0) (n : ℕ), AdmissibleStop F τ →
      (∀ w, τ w ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)) →
      let B := fun w =>
        let T := (τ w).untopD (0 : ℝ≥0)
        Real.exp (φ * X T w - q * (T : ℝ))
      Integrable B P ∧ (∫ w, B w ∂P) = 1) →
    russianGameValue P F X q x δ = v x ∧
      RussianGameSaddle P F X q x δ (firstStrictReflectedAbove X x z) σs := by
  intro v u hFresh hOpt
  have hq0 := hψ.trans hq
  obtain ⟨_, hZ0, _⟩ := sourceRussianScaleZBasicV1 q W hq0.le hW.2.2.1 hW.2.1
  have hL (y : ℝ) (hy : z ≤ y) : v y = Real.exp y := by
    unfold v
    rw [hZ0 _ (sub_nonpos.mpr hy),mul_one]
  have hU : v 0 = 1+δ := by unfold v; rw [Real.exp_zero,one_mul,sub_zero,hPen]
  have hOb (y : ℝ) (hy : 0 ≤ y) : Real.exp y ≤ v y ∧ v y ≤ Real.exp y + δ := by
    have he := sourceRussianGamePremiumAndAllStopsV1.1 q z φ W hq0.le hz hφ.le hW.2.2.1 hW.2.1 hTilt y hy
    refine ⟨he.1,he.2.trans ?_⟩
    rw [hPen]
    ring_nf
    rfl
  have hGood := (sourceBVGoodPathsV1 P F X ψ d S J hX hBV).2
  have hY := hGood.mono (fun w hw => sourceRussianGameDrawdownNonnegativeV1 X x w hw.2.2)
  let τs := firstStrictReflectedAbove X x z
  have hHit : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs w = ↑t →
      z ≤ max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w := by
    filter_upwards [sourceFirstDrawdownContactBVV1 P F X ψ d S J x z hX hBV hτs.2] with w hw t ht
    change z ≤ max x (pathSupAt X (τs w) w) - X ((τs w).untopD 0) w at hw
    simpa only [ht,WithTop.untopD_coe] using hw
  have hI := sourceRussianGameRewardIntegrableV1 P F X ψ d S J q x hX hBV hq hq0.le hx
  have hEnv := Kyprianou.Ch09.Games.russianGameEnvelopeAndTerminalDecayV1 P X ψ d S J q x δ hBV hψ hq hδ
  refine sourceRussianGameLowFromStoppedV1 P F X q x z δ v τs σs hτs.1 hσs hx
    hOb hL hU hY hHit hContact hFrozen hEnv ?_ ?_
  · intro τ σ hτ hσ hf
    let ρ := fun w => min (τ w) (σ w)
    have hρ : AdmissibleFiniteStop P F ρ := ⟨(show IsStoppingTime F τ from hτ).min hσ, hf⟩
    have hState := (sourceRussianStoppedStateLawV1 P F X ψ d S J x hx hX hBV ρ hρ).1.snd.fst
    exact (sourceRussianGameSettlementAndOrderV1.2 P F X q x δ hδ τ σ hτ hσ hf hState
      (hY.mono (fun w hw => hw _)) (hI ρ hρ.1)).1
  · intro τ n ht hb
    have hτ : AdmissibleFiniteStop P F τ :=
      ⟨ht, ae_of_all P (fun w => ne_top_of_le_ne_top WithTop.coe_ne_top (hb w))⟩
    obtain ⟨hB, hBe⟩ := hOpt τ n ht hb
    exact sourceRussianGameLowStoppedValuesV1 P F X ψ d S J q x z φ c W hX hBV
      hq0 hx hφ hc hW H hHm hH hτs hFresh τ hτ hB hBe
