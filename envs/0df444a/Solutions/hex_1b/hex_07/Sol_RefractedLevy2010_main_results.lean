-- Prove2me | solution 1 for RefractedLevy2010.main_results
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T09:54:11.899862+00:00
-- url     : https://prove2.me/submissions/a0143559-e31e-4d61-833e-14e3afeb4b34
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_32.hex_2d.Thm_RefractedLevy2010_theorem1
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_75.hex_b9.Thm_RefractedLevy2010_theorem4
import Theorems.hex_c1.hex_6c.Thm_RefractedLevy2010_theorem5_up
import Theorems.hex_71.hex_c7.Thm_RefractedLevy2010_theorem5_down
import Theorems.hex_25.hex_30.Thm_RefractedLevy2010_theorem5_ruin
import Theorems.hex_1d.hex_c2.Thm_RefractedLevy2010_theorem6_band
import Theorems.hex_65.hex_c5.Thm_RefractedLevy2010_theorem6_down
import Theorems.hex_96.hex_8d.Thm_RefractedLevy2010_theorem6_up
import Theorems.hex_5a.hex_4b.Thm_RefractedLevy2010_theorem6_full
import Theorems.hex_70.hex_ce.Thm_RefractedLevy2010_theorem7
import Theorems.hex_6c.hex_d5.Thm_RefractedLevy2010_lemma12
import Theorems.hex_82.hex_67.Thm_RefractedLevy2010_prop15
import Theorems.hex_96.hex_52.Thm_RefractedLevy2010_theorem16
import Theorems.hex_0f.hex_2d.Thm_RefractedLevy2010_prop18
import Theorems.hex_d4.hex_2d.Thm_RefractedLevy2010_cor19
import Theorems.hex_1c.hex_9a.Thm_RefractedLevy2010_lemma20
import Theorems.hex_70.hex_16.Thm_RefractedLevy2010_lemma21
import Theorems.hex_c8.hex_54.Thm_RefractedLevy2010_cor22
import Theorems.hex_23.hex_c2.Thm_RefractedLevy2010_dividends
import Theorems.hex_69.hex_37.Thm_RefractedLevy2010_smoothFit
import Theorems.hex_9f.hex_9d.Thm_RefractedLevy2010_jointRuin
import Theorems.hex_65.hex_d2.Thm_RefractedLevy2010_appendix23
import Theorems.hex_50.hex_08.Thm_RefractedLevy2010_convolution
import Theorems.hex_d8.hex_60.Thm_RefractedLevy2010_example1
import Theorems.hex_42.hex_f1.Thm_RefractedLevy2010_example2
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ),
      ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q),
      ∃ (W V : ℝ → ℝ) (p r : ℝ), IsScaleFunction X q W ∧
      IsScale (fun θ => X.ψ θ - δ*θ) q V ∧
      IsRoot X.ψ q p ∧ IsRoot (fun θ => X.ψ θ - δ*θ) q r ∧
      (0 < q → 0 < p ∧ p < r)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a),
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0 ∧
    exitValue P q (lower U 0) {ω | lower U 0 ω < upper U a ω} =
      z W V q δ b x - z W V q δ b a / w W V δ b a 0 * w W V δ b x 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (hx : x ≤ a) (hb : b ≤ a),
      exitValue P q (upper U a) Set.univ = h V δ b p x / h V δ b p a) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      exitValue P q (lower U 0) Set.univ =
      z W V q δ b x -
        q * tailLaplace W r b / tailLaplace (deriv W) r b * w W V δ b x 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P)
    (hprofit : δ < ∫ ω, X.X 1 ω ∂P) (hx : 0 ≤ x) (hb : 0 ≤ b),
      exitValue P 0 (lower U 0) Set.univ =
      1 - ((∫ ω, X.X 1 ω ∂P) - δ) / (1 - δ * W b) * w W V δ b x 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a),
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      HasDensity P U q (lower U 0) (downDensity W V δ b r x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (hx : x ≤ a) (hb : b ≤ a),
      HasDensity P U q (upper U a) (upDensity W V δ b p a x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r),
      HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      exitValue P q (lower U 0)
      {ω | U (lower U 0 ω).toNNReal ω = 0} =
      if x = 0 ∧ ¬ X.BoundedVariation then 1
      else if X.σ = 0 then 0
      else X.σ^2/2 * (rightDeriv W x +
        δ * (∫ z in b..x, V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b / tailLaplace (deriv W) r b *
          w W V δ b x 0)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n)),
      ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧ UniformOnCompacts P Un U) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U)
    (hatom : NoOccupationAtom P U b),
      IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (m u v : ℝ) (hm : 0 ≤ m) (hmu : m ≤ u) (huv : u ≤ v),
      (∫ s in Ioi (0 : ℝ),
      (∫ y in Iio (-s), W (s+y+m) ∂X.ν) *
        (V (v-m-s) / V (v-m) * V (u-m) - V (u-m-s))) =
      -V (u-m) / V (v-m) * w W V δ m v 0 + w W V δ m u 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a),
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r),
      HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (Wn Vn : ℕ → ℝ → ℝ) (pn rn : ℕ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ - δ*θ) q (rn n)),
      (∀ᵐ y ∂volume, Tendsto
      (fun n => fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y)
      atTop (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, l ≤ u →
      Tendsto (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u))
        atTop (𝓝 (∫⁻ y in Icc l u, ENNReal.ofReal (fullDensity W V δ b p r x y)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U),
      ∀ a : ℝ, NoOccupationAtom P U a) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U),
      ∀ a : ℝ, NoOccupationAtom P U a) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      ENNReal.ofReal δ * occupation P U q (lower U 0) (Ioi b) =
      ENNReal.ofReal (dividendFormula W V q δ b r x) ∧
      0 ≤ dividendFormula W V q δ b r x) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (b : ℝ) (hb : 0 < b)
    (hWreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hVreg : ContDiffOn ℝ 1 V (Ioi 0)),
      DifferentiableAt ℝ (dividendFormula W V q δ b r) b ↔
      ¬ X.BoundedVariation ∨ r * Real.exp (r*b) * tailLaplace (deriv W) r b = deriv W b) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P) (hprofit : δ < ∫ ω, X.X 1 ω ∂P)
    (hx : 0 ≤ x) (hb : 0 ≤ b)
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAneg : A ⊆ Iio 0) (hBpos : B ⊆ Ici 0),
      P {ω | lower U 0 ω < ⊤ ∧ U (lower U 0 ω).toNNReal ω ∈ A ∧
      leftValue U (lower U 0 ω).toNNReal ω ∈ B} =
      ∫⁻ y in B, X.ν {z | y+z ∈ A} *
        ENNReal.ofReal (w W V δ b x 0 * (1-δ*W (b-y))/(1-δ*W b) -
          kernel W V δ b x y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a),
      (∀ x ≤ a, let U := baseProcess X x
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x / W a) ∧
    (∀ x ∈ Icc 0 a, let U := baseProcess X x
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
        (baseDensity W a x)) ∧
    (∀ x ∈ Icc 0 a, ∀ f g : ℝ → ℝ,
      Measurable f → Measurable g →
      (∀ y, 0 ≤ f y ∧ 0 ≤ g y) →
      (∃ M : ℝ, ∀ y, f y ≤ M ∧ g y ≤ M) →
      (X.BoundedVariation ∨ f 0 * g 0 = 0) →
      let U := baseProcess X x
      (∫ ω, if lower U 0 ω < upper U a ω then
        Real.exp (-q*(lower U 0 ω).toReal) *
          f (U (lower U 0 ω).toNNReal ω) *
          g (leftValue U (lower U 0 ω).toNNReal ω) else 0 ∂P) =
        ∫ y in Icc 0 a, (∫ s in Iio (-y), f (y+s) * g y ∂X.ν) *
          baseDensity W a x y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 ≤ a),
      δ * (∫ y in (0 : ℝ)..a, V (a-y)*W y) =
      (∫ y in (0 : ℝ)..a, V y) - (∫ y in (0 : ℝ)..a, W y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : δ < c)
    (hψ : ∀ θ ≥ (0 : ℝ), X.ψ θ = Real.rpow θ α + c*θ)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      (∀ y : ℝ, Summable
      (fun n : ℕ => y^n / Real.Gamma ((α-1)*(n : ℝ)+1))) ∧
    IsScaleFunction X 0 (stableScale α c) ∧
    IsScale (fun θ => X.ψ θ - δ*θ) 0 (stableScale α (c-δ)) ∧
    exitValue P 0 (lower U 0) Set.univ =
      1 - (c-δ)/(c-δ+δ*mittagLeffler (α-1) (-c*Real.rpow b (α-1))) *
        (1-mittagLeffler (α-1) (-c*Real.rpow x (α-1)) -
          c*δ*(α-1)/(c-δ) * (∫ y in b..x,
            (if 0 ≤ x-y then
              1-mittagLeffler (α-1) (-(c-δ)*Real.rpow (x-y) (α-1)) else 0) *
            deriv (mittagLeffler (α-1)) (-c*Real.rpow y (α-1)) *
              Real.rpow y (α-2)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (n : ℕ) (c l : ℝ) (A α : Fin (n+1) → ℝ)
    (hl : 0 < l) (hc : δ < c)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i)
    (hsum : ∑ i, A i = 1) (hdist : Function.Injective α)
    (hBV : X.BoundedVariation) (hdrift : X.drift = c)
    (hν : X.ν = volume.withDensity (fun y : ℝ => if y < 0 then
      ENNReal.ofReal (l * ∑ i, A i * α i * Real.exp (α i*y)) else 0))
    (hprofit : l * (∑ i, A i / α i) < c)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      let ψ := hyperExponent c l A α
    (∀ θ ≥ (0 : ℝ), X.ψ θ = ψ θ) ∧
    ∃ θ ρ : Fin (n+2) → ℝ,
      Function.Injective θ ∧ Function.Injective ρ ∧
      θ 0 = p ∧ ρ 0 = r ∧
      (∀ i, i ≠ 0 → θ i < 0 ∧ ρ i < 0) ∧
      (∀ i j, θ i ≠ -α j ∧ ρ i ≠ -α j) ∧
      (∀ i, ψ (θ i) = q ∧ ψ (ρ i) - δ*ρ i = q) ∧
      (∀ i j, θ i ≠ ρ j) ∧
      (∀ t : ℝ, (∀ j, t ≠ -α j) →
        ((ψ t = q ↔ ∃ i, t = θ i) ∧
          (ψ t - δ*t = q ↔ ∃ i, t = ρ i))) ∧
      (∀ i, deriv ψ (θ i) ≠ 0 ∧ deriv ψ (ρ i) - δ ≠ 0) ∧
      let D := fun i => 1 / deriv ψ (θ i)
      let E := fun j => 1 / (deriv ψ (ρ j) - δ)
      let F := r * ∑ i, D i * θ i * Real.exp (θ i*b) / (r-θ i)
      (∀ t ≥ (0 : ℝ), W t = ∑ i, D i * Real.exp (θ i*t)) ∧
      (∀ t ≥ (0 : ℝ), V t = ∑ j, E j * Real.exp (ρ j*t)) ∧
      0 < F ∧
      ((∑ i, E 0 / (ρ 0-θ i) * D i * θ i * Real.exp (θ i*b))/F -
        E 0 / ρ 0 = 0) ∧
      ENNReal.ofReal δ * occupation P U q (lower U 0) (Ioi b) =
        ENNReal.ofReal (if x ≤ b then (∑ i, D i * Real.exp (θ i*x))/F
          else δ/q + δ * ∑ j, ((∑ i, E j / (ρ j-θ i) * D i * θ i *
            Real.exp (θ i*b))/F - E j/ρ j)*Real.exp (ρ j*(x-b)))) := by
  exact ⟨@RefractedLevy2010.theorem1,
    @RefractedLevy2010.scalePair,
    @RefractedLevy2010.theorem4,
    @RefractedLevy2010.theorem5_up,
    @RefractedLevy2010.theorem5_down,
    @RefractedLevy2010.theorem5_ruin,
    @RefractedLevy2010.theorem6_band,
    @RefractedLevy2010.theorem6_down,
    @RefractedLevy2010.theorem6_up,
    @RefractedLevy2010.theorem6_full,
    @RefractedLevy2010.theorem7,
    @RefractedLevy2010.lemma12,
    @RefractedLevy2010.prop15,
    @RefractedLevy2010.theorem16,
    @RefractedLevy2010.prop18,
    @RefractedLevy2010.cor19,
    @RefractedLevy2010.lemma20,
    @RefractedLevy2010.lemma21,
    @RefractedLevy2010.cor22,
    @RefractedLevy2010.dividends,
    @RefractedLevy2010.smoothFit,
    @RefractedLevy2010.jointRuin,
    @RefractedLevy2010.appendix23,
    @RefractedLevy2010.convolution,
    @RefractedLevy2010.example1,
    @RefractedLevy2010.example2⟩
