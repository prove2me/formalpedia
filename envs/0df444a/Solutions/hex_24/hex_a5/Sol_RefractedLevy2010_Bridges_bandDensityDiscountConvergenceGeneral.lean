-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bandDensityDiscountConvergenceGeneral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:43.644953+00:00
-- url     : https://prove2.me/submissions/0754dbb3-f942-4fca-ae7b-1fb955c18cd2

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_23.hex_48.Thm_RefractedLevy2010_Bridges_scalePairDiscountConvergence
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
import Theorems.hex_55.hex_56.Thm_RefractedLevy2010_Bridges_refractionWConvergence
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q Q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 q))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ y, Tendsto (fun n => bandDensity (Wn n) (Vn n) δ b a x y) atTop
      (𝓝 (bandDensity W V δ b a x y))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, bandDensity (Wn n) (Vn n) δ b a x y ≤ C := by
  obtain ⟨hWp,hVp,hUniform⟩ := Bridges.scalePairDiscountConvergence X δ q Q hδ hq hQ
    qn hqn hLim W V hW hV Wn Vn hWn hVn
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYno : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hBV : X.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have hYd : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
    exact hYd.not_ge H.2
  have shifted (s : ℝ) (F : ℝ → ℝ) (hF : IsScale (fun θ => X.ψ θ-δ*θ) s F) :
      IsScaleFunction Y s F := by
    refine ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hF.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hWu (c d : ℝ) (hc : 0 ≤ c) (_ : c ≤ d) : TendstoUniformlyOn Wn W atTop (Icc c d) :=
    (hUniform _ (fun _ hu => hc.trans hu.1) isCompact_Icc).1
  have hVu (c d : ℝ) (hc : 0 ≤ c) (_ : c ≤ d) : TendstoUniformlyOn Vn V atTop (Icc c d) :=
    (hUniform _ (fun _ hu => hc.trans hu.1) isCompact_Icc).2
  have hWm (n : ℕ) : Monotone (Wn n) := (Bridges.classicalScaleGlobalShape (Wn n)
    (hWn n).1 (hWn n).2.1 (hWn n).2.2.1 (hWn n).2.2.2.1).2.1
  have hWmon := (Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1).2.1
  have hVnon := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have hw (t y : ℝ) (hy : y ≤ b) : Tendsto (fun n => w (Wn n) (Vn n) δ b t y) atTop (𝓝 (w W V δ b t y)) :=
    Bridges.refractionWConvergence W V Wn Vn δ b t y hy hV.1 (fun n => (hVn n).1)
      hWp hWm (Bridges.scaleAbsolutelyContinuous X hXno q hq W hW)
      (fun n => Bridges.scaleAbsolutelyContinuous X hXno (qn n) (hqn n).1 (Wn n) (hWn n))
      (Bridges.scaleAbsolutelyContinuous Y hYno q hq V (shifted _ _ hV))
      (fun n => Bridges.scaleAbsolutelyContinuous Y hYno (qn n) (hqn n).1 (Vn n) (shifted _ _ (hVn n)))
      hWu hVu
  have hWa := Bridges.scalePositiveOnInterior X hXno q hq W hW a ha
  have hwa : 0 < w W V δ b a 0 := by
    have hI : 0 ≤ ∫ z in b..a,V (a-z)*deriv W z :=
      intervalIntegral.integral_nonneg hba (fun z _ => mul_nonneg (hVnon _) hWmon.deriv_nonneg)
    simpa only [w,sub_zero] using hWa.trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hI))
  let R (n : ℕ) := w (Wn n) (Vn n) δ b x 0/w (Wn n) (Vn n) δ b a 0
  let R₀ := w W V δ b x 0/w W V δ b a 0
  have hR : Tendsto R atTop (𝓝 R₀) := (hw x 0 hb).div (hw a 0 hb) hwa.ne'
  have hK (t y : ℝ) : Tendsto (fun n => kernel (Wn n) (Vn n) δ b t y) atTop
      (𝓝 (kernel W V δ b t y)) := by
    by_cases hby : b ≤ y
    · simpa only [kernel,if_pos hby] using hVp (t-y)
    · simpa only [kernel,if_neg hby] using hw t y (le_of_not_ge hby)
  constructor
  · intro y
    by_cases hy : 0 ≤ y ∧ y ≤ a
    · simpa only [bandDensity,if_pos hy,R,R₀] using (hR.mul (hK a y)).sub (hK x y)
    · simp [bandDensity,hy]
  let K (n : ℕ) := Wn n a + (1+δ*Wn n a)*Vn n a
  let M := |W a + (1+δ*W a)*V a|+1
  let A := |R₀|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hKt : Tendsto K atTop (𝓝 (W a + (1+δ*W a)*V a)) :=
    (hWp a).add (((hWp a).const_mul δ).const_add 1 |>.mul (hVp a))
  have hKlt : W a+(1+δ*W a)*V a < M := by dsimp [M]; linarith [le_abs_self (W a+(1+δ*W a)*V a)]
  refine ⟨A*M,mul_nonneg hA hM,?_⟩
  filter_upwards [(tendsto_order.mp hKt).2 M hKlt,(tendsto_order.mp hR.abs).2 A (by dsimp [A]; linarith)]
    with n hKn hRn
  intro y
  by_cases hy : 0 ≤ y ∧ y ≤ a
  · rw [bandDensity,if_pos hy]
    obtain ⟨hYa0,hYa⟩ := (Bridges.refractedKernelBandShape X hXno (qn n) δ b a a
      (hqn n).1 hδ.1.le hb ha.le le_rfl (Wn n) (Vn n) (hWn n) (hVn n)).2.2.1 y hy
    have hYx0 := ((Bridges.refractedKernelBandShape X hXno (qn n) δ b x a
      (hqn n).1 hδ.1.le hb hx hxa (Wn n) (Vn n) (hWn n) (hVn n)).2.2.1 y hy).1
    exact (sub_le_self _ hYx0).trans (mul_le_mul ((le_abs_self (R n)).trans hRn.le)
        (hYa.trans hKn.le) hYa0 hA)
  · rw [bandDensity,if_neg hy]
    exact mul_nonneg hA hM
