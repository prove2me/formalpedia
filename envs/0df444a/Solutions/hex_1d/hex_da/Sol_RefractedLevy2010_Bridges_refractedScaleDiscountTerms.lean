-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedScaleDiscountTerms
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:48.125259+00:00
-- url     : https://prove2.me/submissions/80946086-154c-4b1d-aff2-e9c9198e1028

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_23.hex_48.Thm_RefractedLevy2010_Bridges_scalePairDiscountConvergence
import Theorems.hex_55.hex_56.Thm_RefractedLevy2010_Bridges_refractionWConvergence
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_22.hex_b1.Thm_RefractedLevy2010_Bridges_compactProductIntegralLimit

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x Q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hQ : 0 ≤ Q)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 0))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) 0 V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ y, Tendsto (fun n => Wn n y) atTop (𝓝 (W y))) ∧
    Tendsto (fun n => w (Wn n) (Vn n) δ b x 0) atTop (𝓝 (w W V δ b x 0)) ∧
    (∀ y, Tendsto (fun n => kernel (Wn n) (Vn n) δ b x y) atTop (𝓝 (kernel W V δ b x y))) ∧
    Tendsto (fun n => z (Wn n) (Vn n) (qn n) δ b x) atTop (𝓝 1) := by
  obtain ⟨hWp,hVp,hUniform⟩ := Bridges.scalePairDiscountConvergence X δ 0 Q hδ le_rfl hQ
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
  have hWsh (n : ℕ) := Bridges.classicalScaleGlobalShape (Wn n)
    (hWn n).1 (hWn n).2.1 (hWn n).2.2.1 (hWn n).2.2.2.1
  have hVsh (n : ℕ) := Bridges.classicalScaleGlobalShape (Vn n)
    (hVn n).1 (hVn n).2.1 (hVn n).2.2.1 (hVn n).2.2.2.1
  have hw (y : ℝ) (hy : y ≤ b) : Tendsto (fun n => w (Wn n) (Vn n) δ b x y) atTop (𝓝 (w W V δ b x y)) :=
    Bridges.refractionWConvergence W V Wn Vn δ b x y hy hV.1 (fun n => (hVn n).1)
      hWp (fun n => (hWsh n).2.1) (Bridges.scaleAbsolutelyContinuous X hXno 0 le_rfl W hW)
      (fun n => Bridges.scaleAbsolutelyContinuous X hXno (qn n) (hqn n).1 (Wn n) (hWn n))
      (Bridges.scaleAbsolutelyContinuous Y hYno 0 le_rfl V (shifted _ _ hV))
      (fun n => Bridges.scaleAbsolutelyContinuous Y hYno (qn n) (hqn n).1 (Vn n) (shifted _ _ (hVn n)))
      hWu hVu
  have hK (y : ℝ) : Tendsto (fun n => kernel (Wn n) (Vn n) δ b x y) atTop
      (𝓝 (kernel W V δ b x y)) := by
    by_cases hby : b ≤ y
    · simpa only [kernel,if_pos hby] using hVp (x-y)
    · simpa only [kernel,if_neg hby] using hw y (le_of_not_ge hby)
  let M := |W x|+1
  let N := |V x|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hWb : ∀ᶠ n in atTop, ∀ y ∈ Icc 0 x, ‖Wn n y‖ ≤ M := by
    filter_upwards [(tendsto_order.mp (hWp x)).2 M (by dsimp [M]; linarith [le_abs_self (W x)])]
      with n hn y hy
    rw [Real.norm_eq_abs,abs_of_nonneg ((hWsh n).2.2 _)]
    exact ((hWsh n).2.1 hy.2).trans hn.le
  have hWI : Tendsto (fun n => ∫ y in (0 : ℝ)..x,Wn n y) atTop (𝓝 (∫ y in (0 : ℝ)..x,W y)) := by
    have hh := Bridges.compactProductIntegralLimit (fun _ _ => 1) Wn (fun _ => 1) W 0 x 1 M hx
      zero_le_one hM (fun _ => measurable_const) (fun n => (hWsh n).1)
      (fun _ _ => tendsto_const_nhds) (fun y _ => hWp y)
      (Eventually.of_forall fun _ _ _ => by simp) hWb
    simpa only [one_mul] using hh
  have hVI : Tendsto (fun n => ∫ y in b..x,Vn n (x-y)*Wn n y) atTop
      (𝓝 (∫ y in b..x,V (x-y)*W y)) := by
    by_cases hbx : b ≤ x
    · apply Bridges.compactProductIntegralLimit _ _ _ _ b x N M hbx hN hM
        (fun n => (hVsh n).1.comp (measurable_const.sub measurable_id)) (fun n => (hWsh n).1)
        (fun y _ => hVp (x-y)) (fun y _ => hWp y) ?_ ?_
      · filter_upwards [(tendsto_order.mp (hVp x)).2 N (by dsimp [N]; linarith [le_abs_self (V x)])]
          with n hn y hy
        change ‖Vn n (x-y)‖ ≤ N
        rw [Real.norm_eq_abs,abs_of_nonneg ((hVsh n).2.2 _)]
        exact ((hVsh n).2.1 (sub_le_self _ (hb.trans hy.1))).trans hn.le
      · exact hWb.mono (fun n H y hy => H y ⟨hb.trans hy.1,hy.2⟩)
    · have hxb : x ≤ b := le_of_not_ge hbx
      have hZ (V' W' : ℝ → ℝ) (hV' : ∀ y < 0, V' y = 0) : (∫ y in b..x,V' (x-y)*W' y)=0 := by
        rw [intervalIntegral.integral_of_ge hxb]
        have he : (∫ y in Ioc x b,V' (x-y)*W' y) = 0 := by
          calc
            _ = ∫ y in Ioc x b,(0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun y hy => by
              change V' (x-y)*W' y = 0
              rw [hV' _ (sub_neg.mpr hy.1),zero_mul])
            _ = 0 := by simp
        rw [he,neg_zero]
      simp only [hZ V W hV.1,hZ (Vn _) (Wn _) (hVn _).1,tendsto_const_nhds]
  refine ⟨hWp,hw 0 hb,hK,?_⟩
  have H := ((hLim.mul hWI).const_add 1).add ((hLim.const_mul δ).mul hVI)
  simpa only [z,Z,zero_mul,mul_zero,add_zero] using H
