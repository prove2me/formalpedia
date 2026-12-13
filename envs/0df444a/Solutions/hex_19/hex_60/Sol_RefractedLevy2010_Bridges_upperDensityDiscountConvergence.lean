-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperDensityDiscountConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:26:58.968379+00:00
-- url     : https://prove2.me/submissions/eb0fca7c-e5fd-4ebb-9eb7-0889e27397fa

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_23.hex_48.Thm_RefractedLevy2010_Bridges_scalePairDiscountConvergence
import Theorems.hex_4c.hex_82.Thm_RefractedLevy2010_Bridges_refractionHConvergence
import Theorems.hex_55.hex_56.Thm_RefractedLevy2010_Bridges_refractionWConvergence
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
import Theorems.hex_99.hex_f4.Thm_RefractedLevy2010_Bridges_refractedKernelTranslation

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q Q p : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (hb : b ≤ a) (hx : x ≤ a) (hp0 : 0 ≤ p)
    (qn pn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q)
    (hLim : Tendsto qn atTop (𝓝 q)) (hPL : Tendsto pn atTop (𝓝 p))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ y, Tendsto (fun n => upDensity (Wn n) (Vn n) δ b (pn n) a x y) atTop
      (𝓝 (upDensity W V δ b p a x y))) ∧
    ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u,
      upDensity (Wn n) (Vn n) δ b (pn n) a x y ≤ C := by
  obtain ⟨hWp,hVp,hUniform⟩ := Bridges.scalePairDiscountConvergence X δ q Q hδ hq hQ
    qn hqn hLim W V hW hV Wn Vn hWn hVn
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYno : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hBV : X.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have hh : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
    exact hh.not_ge H.2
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
  have hw (t y : ℝ) (hy : y ≤ b) : Tendsto (fun n => w (Wn n) (Vn n) δ b t y) atTop (𝓝 (w W V δ b t y)) :=
    Bridges.refractionWConvergence W V Wn Vn δ b t y hy hV.1 (fun n => (hVn n).1)
      hWp hWm (Bridges.scaleAbsolutelyContinuous X hXno q hq W hW)
      (fun n => Bridges.scaleAbsolutelyContinuous X hXno (qn n) (hqn n).1 (Wn n) (hWn n))
      (Bridges.scaleAbsolutelyContinuous Y hYno q hq V (shifted _ _ hV))
      (fun n => Bridges.scaleAbsolutelyContinuous Y hYno (qn n) (hqn n).1 (Vn n) (shifted _ _ (hVn n)))
      hWu hVu
  have hK (t y : ℝ) : Tendsto (fun n => kernel (Wn n) (Vn n) δ b t y) atTop
      (𝓝 (kernel W V δ b t y)) := by
    by_cases hby : b ≤ y
    · simpa only [kernel,if_pos hby] using hVp (t-y)
    · simpa only [kernel,if_neg hby] using hw t y (le_of_not_ge hby)
  have hh (t : ℝ) : Tendsto (fun n => h (Vn n) δ b (pn n) t) atTop (𝓝 (h V δ b p t)) :=
    Bridges.refractionHConvergence V Vn p pn δ b t hPL hV.1 (fun n => (hVn n).1)
      hV.2.2.1 (fun n => (hVn n).2.2.1) hVu
  have hVp' := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have ha : 0 < h V δ b p a := by
    unfold h
    exact (Real.exp_pos _).trans_le (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hδ.1.le hp0) (intervalIntegral.integral_nonneg hb
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (hVp' _)))))
  let R (n : ℕ) := h (Vn n) δ b (pn n) x/h (Vn n) δ b (pn n) a
  let R₀ := h V δ b p x/h V δ b p a
  have hR : Tendsto R atTop (𝓝 R₀) := (hh x).div (hh a) ha.ne'
  constructor
  · intro y
    by_cases hy : y ≤ a
    · simpa only [upDensity,if_pos hy,R,R₀] using (hR.mul (hK a y)).sub (hK x y)
    · simp [upDensity,hy]
  · intro l u
    let d := |a|+|b|+|x|+|l|+1
    have hda : 0 ≤ a+d := by dsimp [d]; linarith [neg_abs_le a,abs_nonneg b,abs_nonneg x,abs_nonneg l]
    have hdb : 0 ≤ b+d := by dsimp [d]; linarith [neg_abs_le b,abs_nonneg a,abs_nonneg x,abs_nonneg l]
    have hdx : 0 ≤ x+d := by dsimp [d]; linarith [neg_abs_le x,abs_nonneg b,abs_nonneg a,abs_nonneg l]
    let K (n : ℕ) := Wn n (a+d) + (1+δ*Wn n (a+d))*Vn n (a+d)
    let M := |W (a+d) + (1+δ*W (a+d))*V (a+d)|+1
    let A := |R₀|+1
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hKt : Tendsto K atTop (𝓝 (W (a+d) + (1+δ*W (a+d))*V (a+d))) :=
      (hWp _).add (((hWp _).const_mul δ).const_add 1 |>.mul (hVp _))
    have hKlt : W (a+d)+(1+δ*W (a+d))*V (a+d) < M := by
      dsimp [M]; linarith [le_abs_self (W (a+d)+(1+δ*W (a+d))*V (a+d))]
    refine ⟨A*M,mul_nonneg hA hM,?_⟩
    filter_upwards [(tendsto_order.mp hKt).2 M hKlt,(tendsto_order.mp hR.abs).2 A (by dsimp [A]; linarith)]
      with n hKn hRn
    intro y hy
    by_cases hya : y ≤ a
    · rw [upDensity,if_pos hya]
      have hdy : 0 ≤ y+d := by dsimp [d]; linarith [hy.1,neg_abs_le l,abs_nonneg x,abs_nonneg b,abs_nonneg a]
      have hz (t : ℝ) (ht : 0 ≤ t+d) (hta : t ≤ a) :
          0 ≤ kernel (Wn n) (Vn n) δ b t y ∧ kernel (Wn n) (Vn n) δ b t y ≤ K n := by
        rw [← (Bridges.refractedKernelTranslation (Wn n) (Vn n) δ b t y d).2]
        exact (Bridges.refractedKernelBandShape X hXno (qn n) δ (b+d) (t+d) (a+d)
          (hqn n).1 hδ.1.le hdb ht (by linarith) (Wn n) (Vn n) (hWn n) (hVn n)).2.2.1
            (y+d) ⟨hdy,by linarith⟩
      have hYa := hz a hda le_rfl
      exact (sub_le_self _ (hz x hdx hx).1).trans (mul_le_mul ((le_abs_self (R n)).trans hRn.le)
        (hYa.2.trans hKn.le) hYa.1 hA)
    · rw [upDensity,if_neg hya]
      exact mul_nonneg hA hM
