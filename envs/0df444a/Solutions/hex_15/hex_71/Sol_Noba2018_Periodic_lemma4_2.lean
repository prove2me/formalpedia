-- Prove2me | solution 1 for Noba2018.Periodic.lemma4_2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:52.384163+00:00
-- url     : https://prove2.me/submissions/06c1482e-eaab-4ddd-81cd-3a03b960cad8

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Theorems.hex_4c.hex_6f.Thm_Noba2018_Periodic_Bridges_derivAcrossPositiveBarrier
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_08.hex_0b.Thm_Noba2018_Periodic_Bridges_profileJetAway
import Mathlib.Tactic
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

private theorem joinProfileDerivativesLocal (b : ℝ) (hb : 0 < b) (F D E : ℝ → ℝ)
    (hF : ContinuousOn F (Ioi 0)) (hD : ContinuousOn D (Ioi 0))
    (hE : ContinuousOn E (Ioi 0))
    (hFD : ∀ x > 0, x ≠ b → HasDerivAt F (D x) x)
    (hDE : ∀ x > 0, x ≠ b → HasDerivAt D (E x) x) :
    ContDiffOn ℝ 2 F (Ioi 0) ∧
    ∀ G : ℝ → ℝ, ContinuousOn G (Ioi 0) →
      (∀ x > 0, x ≠ b → HasDerivAt E (G x) x) → ContDiffOn ℝ 3 F (Ioi 0) := by
  let S := Ioi (0 : ℝ)
  have ho : IsOpen S := isOpen_Ioi
  have up (n : ℕ) (f g : ℝ → ℝ) (hd : ∀ x ∈ S, HasDerivAt f (g x) x)
      (hc : ContDiffOn ℝ (n : WithTop ℕ∞) g S) : ContDiffOn ℝ ((n : WithTop ℕ∞)+1) f S := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen ho).2 ⟨?_,?_,?_⟩
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · intro hn
      simp at hn
    · exact hc.congr (fun x hx => (hd x hx).deriv)
  have a := Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier b hb F D hF hD hFD
  have c := Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier b hb D E hD hE hDE
  have c₂ : ContDiffOn ℝ 1 D S := by
    simpa using up 0 D E c (contDiffOn_zero.2 hE)
  refine ⟨?_,?_⟩
  · have hn : (1 : WithTop ℕ∞)+1 = 2 := by decide
    simpa only [Nat.cast_one,hn,S] using up 1 F D a c₂
  · intro G hG hEG
    have d := Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier b hb E G hE hG hEG
    have d₁ : ContDiffOn ℝ 1 E S := by
      simpa using up 0 E G d (contDiffOn_zero.2 hG)
    have d₂ : ContDiffOn ℝ 2 D S := by
      have hn : (1 : WithTop ℕ∞)+1 = 2 := by decide
      simpa only [Nat.cast_one,hn] using up 1 D E c d₁
    have hn : (2 : WithTop ℕ∞)+1 = 3 := by decide
    simpa only [Nat.cast_ofNat,hn,S] using up 2 F D a d₂

private theorem smoothFitProfileRegularityLocal (W V : ℝ → ℝ) (r d b : ℝ) (hb : 0 < b) (hd : d ≠ 0)
    (hFit : d = r*deriv W b)
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
    ContDiffOn ℝ 2 F (Ioi 0) ∧ (V 0 = 0 → ContDiffOn ℝ 3 F (Ioi 0)) := by
  dsimp only
  let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
  let D := fun x => r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b)
  let E := fun x => r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
     r*convolution (iteratedDeriv 2 W) V b x)/d-r*V (x-b)
  let G := fun x => r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
    r*V (x-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b x)/d-r*deriv V (x-b)
  let E₀ := fun x => r*(iteratedDeriv 2 W x+r*convolution (iteratedDeriv 2 W) V b x)/d
  let G₀ := fun x => r*(iteratedDeriv 3 W x+r*V (x-b)*iteratedDeriv 2 W b+
      r*convolution (iteratedDeriv 3 W) V b x)/d
  have eE : E = E₀ := by
    funext x
    dsimp [E,E₀]
    field_simp [hd] <;> simp only [hFit] <;> ring
  have eG : G = G₀ := by
    funext x
    dsimp [G,G₀]
    field_simp [hd] <;> simp only [hFit] <;> ring
  have cw (j : ℕ) (hj : j ≤ 3) : Continuous (convolution (iteratedDeriv j W) V b) :=
    Noba2018.Periodic.Bridges.modelConvolutionContinuous V _ b hVc
      ((hWc j hj).mono (fun x hx => hb.trans_le hx))
  have cw₀ : Continuous (convolution W V b) := by simpa using cw 0 (by decide)
  have cw₁ : Continuous (convolution (deriv W) V b) := by simpa using cw 1 (by decide)
  have hw₀ : ContinuousOn W (Ioi 0) := by simpa using hWc 0 (by decide)
  have hw₁ : ContinuousOn (deriv W) (Ioi 0) := by simpa using hWc 1 (by decide)
  have hP := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV0 hVpos hVc hVmon
  have hBB : Continuous (Wdouble V) := continuous_iff_continuousAt.2 (fun t => (hP.2.2 t).continuousAt)
  have C₁ : Continuous (fun x => Wbar V (x-b)) := hP.1.comp (continuous_id.sub continuous_const)
  have C₂ : Continuous (fun x => Wdouble V (x-b)) := hBB.comp (continuous_id.sub continuous_const)
  have cf : ContinuousOn F (Ioi 0) :=
    ((continuousOn_const.mul ((hw₀.add (continuous_const.mul cw₀).continuousOn).sub
      (continuous_const.mul C₁).continuousOn)).div_const _).sub (continuous_const.mul C₂).continuousOn
  have cd : ContinuousOn D (Ioi 0) :=
    ((continuousOn_const.mul (hw₁.add (continuous_const.mul cw₁).continuousOn)).div_const _).sub
      (continuous_const.mul C₁).continuousOn
  have ce : ContinuousOn E (Ioi 0) := by
    rw [eE]
    exact (continuousOn_const.mul ((hWc 2 (by decide)).add
      (continuous_const.mul (cw 2 (by decide))).continuousOn)).div_const _
  have J := Noba2018.Periodic.Bridges.profileJetAway W V r d b hb hV0 hVpos hVc hVmon hVs hWd hWc
  obtain ⟨HC2,HC3⟩ := joinProfileDerivativesLocal b hb F D E cf cd ce
    (fun x hx hxb => (J x hx hxb).1) (fun x hx hxb => (J x hx hxb).2.1)
  refine ⟨HC2,fun h0 => HC3 G ?_ (fun x hx hxb => (J x hx hxb).2.2)⟩
  have hVleft : ContinuousOn V (Iic 0) := by
    apply continuousOn_const.congr
    intro x hx
    rcases (show x ≤ 0 from hx).lt_or_eq with hneg | heq
    · exact hV0 x hneg
    · simpa [heq] using h0
  have hVall : Continuous V := by
    rw [← continuousOn_univ, ← Iic_union_Ici]
    exact hVleft.union_of_isClosed hVc isClosed_Iic isClosed_Ici
  have Cv : Continuous (fun x => V (x-b)) := hVall.comp (continuous_id.sub continuous_const)
  rw [eG]
  exact (continuousOn_const.mul (((hWc 3 (by decide)).add
    ((continuous_const.mul Cv).mul continuous_const).continuousOn).add
    (continuous_const.mul (cw 3 (by decide))).continuousOn)).div_const _

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ b > 0, smoothFit L q r W b →
      (L.BoundedVariation → ContDiffOn ℝ 2 (profile L q r W V b) (Ioi 0)) ∧
      (¬ L.BoundedVariation → ContDiffOn ℝ 3 (profile L q r W V b) (Ioi 0)) := by
  have hK := remark3_2 L hL q r hq hr W V hW hV hcm
  have hw := hK.2.2.1
  have hv := hK.2.2.2.1
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hVdiff (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ V t :=
    (hv.differentiableOn (by simp) t ht).differentiableAt (Ioi_mem_nhds ht)
  have he (j : ℕ) : EqOn (iteratedDeriv j W) (iteratedDerivWithin j W (Ioi 0)) (Ioi 0) :=
    (iteratedDerivWithin_of_isOpen hS).symm
  have hD (j : ℕ) (_ : j ≤ 2) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t := by
    have H := (hw.differentiableOn_iteratedDerivWithin (m:=j)
      (by simp) hS.uniqueDiffOn).congr (he j)
    rw [iteratedDeriv_succ]
    exact ((H t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hC (j : ℕ) (_ : j ≤ 3) : ContinuousOn (iteratedDeriv j W) (Ioi 0) :=
    (hw.continuousOn_iteratedDerivWithin (m:=j) (by simp) hS.uniqueDiffOn).congr (he j)
  have hR := resolvent L hL q r hq hr W V hW hV
  have hPhi : 0 < phi L (q+r) :=
    (Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)).1
  intro b hb hfit
  have hd : phi L (q+r)*g L q r W b ≠ 0 :=
    (mul_pos hPhi (hR.2.2.2.2 b hb.le)).ne'
  obtain ⟨HC2,HC3⟩ :=
    smoothFitProfileRegularityLocal W V r
      (phi L (q+r)*g L q r W b) b hb hd hfit.symm
      hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hVdiff hD hC
  refine ⟨fun _ => HC2,fun hu => HC3 ?_⟩
  exact Noba2018.Periodic.Bridges.unboundedActualOrigin L (q+r) (add_pos hq hr) V hV hu


