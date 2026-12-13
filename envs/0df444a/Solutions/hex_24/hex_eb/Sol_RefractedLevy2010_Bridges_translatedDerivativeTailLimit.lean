-- Prove2me | solution 1 for RefractedLevy2010.Bridges.translatedDerivativeTailLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:21:25.95366+00:00
-- url     : https://prove2.me/submissions/b519d163-2696-465b-856e-d92df5314d8d

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q p r b : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (hpr : p < r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (hWm : Measurable W)
    (hWn : ∀ x, 0 ≤ W x)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi 0))
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hWa : ∀ n, 0 < W (an n))
    (hPt : ∀ z, Tendsto (fun n => W (an n+z)/W (an n)) atTop (𝓝 (Real.exp (p*z))))
    (hB : ∀ᶠ n in atTop, ∀ z : ℝ, W (an n+z)/W (an n) ≤ 2*Real.exp (p*z)) :
    Tendsto (fun n => Real.exp (r*an n)/W (an n)*tailLaplace (deriv W) r (an n+b))
      atTop (𝓝 (p*Real.exp ((p-r)*b)/(r-p))) := by
  let F (n : ℕ) (z : ℝ) := W (an n+z)/W (an n)
  let G (z : ℝ) := Real.exp ((p-r)*z)
  let μ := volume.restrict (Ioi b)
  have hR : 0 < r := hp.trans hpr
  have hG (z : ℝ) : Real.exp (-r*z)*Real.exp (p*z) = G z := by
    dsimp [G]
    rw [← Real.exp_add]
    congr 1
    ring
  have hL : Tendsto (fun n => ∫ z,Real.exp (-r*z)*F n z ∂μ) atTop
      (𝓝 (∫ z,G z ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 2*G z)
    · exact Eventually.of_forall fun n => ((by fun_prop : Measurable (fun z : ℝ => Real.exp (-r*z))).mul
        ((hWm.comp (measurable_const.add measurable_id)).div_const _)).aestronglyMeasurable
    · filter_upwards [hB] with n hn
      exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (hWn _) (hWa n).le))]
        calc
          _ ≤ Real.exp (-r*z)*(2*Real.exp (p*z)) := mul_le_mul_of_nonneg_left (hn z) (Real.exp_pos _).le
          _ = _ := by rw [mul_left_comm,hG]
    · exact (integrableOn_exp_mul_Ioi (sub_neg.mpr hpr) b).const_mul 2
    · exact Eventually.of_forall fun z => hG z ▸ (hPt z).const_mul (Real.exp (-r*z))
  have hGint : (∫ z,G z ∂μ) = Real.exp ((p-r)*b)/(r-p) := by
    dsimp [G,μ]
    rw [integral_exp_mul_Ioi (sub_neg.mpr hpr),show r-p = -(p-r) from by ring,div_neg,neg_div]
  rw [hGint] at hL
  have hPt' := (hPt b).const_mul (Real.exp (-r*b))
  rw [hG b] at hPt'
  have hLim := (hL.const_mul r).sub hPt'
  have hEq : r*(Real.exp ((p-r)*b)/(r-p))-G b = p*Real.exp ((p-r)*b)/(r-p) := by
    dsimp [G]
    field_simp [sub_ne_zero.mpr hpr.ne']
    ring
  rw [hEq] at hLim
  refine hLim.congr' ?_
  filter_upwards [((tendsto_atTop.mp hAn) (-b))] with n hn
  have hnb : 0 ≤ an n+b := by linarith
  have hI' : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi (an n+b)) :=
    hI.mono_set (Ioi_subset_Ioi hnb)
  have hTail := (Bridges.scaleDerivativeTailFormula X hX q hq W hW (an n+b) r hnb hR hI').2
  have ht := (Bridges.translateTailLaplace W r (an n) b hI').2
  have hFint : (∫ z, Real.exp (-r*z)*F n z ∂μ) =
      Real.exp (r*an n)/W (an n)*tailLaplace W r (an n+b) := by
    rw [show (fun z => Real.exp (-r*z)*F n z) =
        fun z => (Real.exp (-r*z)*W (an n+z))/W (an n) from by
          funext z; dsimp [F]; ring,integral_div]
    change tailLaplace (fun z => W (an n+z)) r b/W (an n) = _
    rw [ht]
    ring
  change r*(∫ z,Real.exp (-r*z)*F n z ∂μ)-Real.exp (-r*b)*F n b = _
  rw [hFint,hTail]
  dsimp only [F]
  have hExp : Real.exp (r*an n)*Real.exp (-r*(an n+b)) = Real.exp (-r*b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.exp (r*an n)/W (an n)*(r*tailLaplace W r (an n+b)) -
        (Real.exp (r*an n)*Real.exp (-r*(an n+b)))* (W (an n+b)/W (an n)) := by rw [hExp]; ring
    _ = _ := by ring
