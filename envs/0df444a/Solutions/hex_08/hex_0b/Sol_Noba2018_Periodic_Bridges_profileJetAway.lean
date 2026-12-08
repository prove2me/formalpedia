-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.profileJetAway
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:15:06.074192+00:00
-- url     : https://prove2.me/submissions/2e939c11-d434-48e7-8741-d4690a2619b7

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f8.hex_eb.Thm_Noba2018_Periodic_Bridges_modelConvolutionDeriv
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (r d b : ℝ) (hb : 0 < b)
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
    let D := fun x => r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b)
    let E := fun x => r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
      r*convolution (iteratedDeriv 2 W) V b x)/d-r*V (x-b)
    let G := fun x => r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
      r*V (x-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b x)/d-r*deriv V (x-b)
    ∀ x > 0, x ≠ b → HasDerivAt F (D x) x ∧ HasDerivAt D (E x) x ∧ HasDerivAt E (G x) x := by
  dsimp only
  let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
  let D := fun x => r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b)
  let E := fun x => r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
    r*convolution (iteratedDeriv 2 W) V b x)/d-r*V (x-b)
  let G := fun x => r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
    r*V (x-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b x)/d-r*deriv V (x-b)
  have qC (j : ℕ) (hj : j ≤ 2) (x : ℝ) (hx : x ≠ b) :
      HasDerivAt (convolution (iteratedDeriv j W) V b)
        (V (x-b)*iteratedDeriv j W b+convolution (iteratedDeriv (j+1) W) V b x) x :=
    Noba2018.Periodic.Bridges.modelConvolutionDeriv V _ _ b x hx hVc hV0
      (fun t ht => hWd j hj t (hb.trans_le ht))
      ((hWc (j+1) (by omega)).mono (fun t ht => hb.trans_le ht))
  have hP := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV0 hVpos hVc hVmon
  have qB (x : ℝ) (hx : x ≠ b) : HasDerivAt (fun y => Wbar V (y-b)) (V (x-b)) x := by
    simpa [Function.comp_def] using (hP.2.1 (x-b) (sub_ne_zero.mpr hx)).comp x ((hasDerivAt_id x).sub_const b)
  have qBB (x : ℝ) : HasDerivAt (fun y => Wdouble V (y-b)) (Wbar V (x-b)) x := by
    simpa [Function.comp_def] using (hP.2.2 (x-b)).comp x ((hasDerivAt_id x).sub_const b)
  have qV (x : ℝ) (hx : x ≠ b) : HasDerivAt (fun y => V (y-b)) (deriv V (x-b)) x := by
    have hdV : DifferentiableAt ℝ V (x-b) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hx) with hn | hp
      · apply (hasDerivAt_const (x-b) (0 : ℝ)).differentiableAt.congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hn] with y hy
        exact hV0 y (show y < 0 from hy)
      · exact hVs _ hp
    simpa [Function.comp_def] using hdV.hasDerivAt.comp x ((hasDerivAt_id x).sub_const b)
  have hFD (x : ℝ) (hx0 : 0 < x) (hx : x ≠ b) : HasDerivAt F (D x) x := by
    have h1 : HasDerivAt W (deriv W x) x := by simpa using hWd 0 (by decide) x hx0
    have hc : HasDerivAt (convolution W V b)
        (V (x-b)*W b+convolution (deriv W) V b x) x := by simpa using qC 0 (by decide) x hx
    have H := (((h1.add (hc.const_mul r)).sub ((qB x hx).const_mul (r*W b))).const_mul r).div_const d
    have HH : HasDerivAt F
        (r*(deriv W x+r*(V (x-b)*W b+convolution (deriv W) V b x)-r*W b*V (x-b))/d -
          r*Wbar V (x-b)) x :=
      (H.sub ((qBB x).const_mul r)).congr_of_eventuallyEq (Eventually.of_forall (fun _ => by rfl))
    have hCoeff : r*(deriv W x+r*(V (x-b)*W b+convolution (deriv W) V b x)-r*W b*V (x-b))/d -
        r*Wbar V (x-b) = D x := by dsimp [D]; ring
    rwa [hCoeff] at HH
  have hDE (x : ℝ) (hx0 : 0 < x) (hx : x ≠ b) : HasDerivAt D (E x) x := by
    have h1 : HasDerivAt (deriv W) (iteratedDeriv 2 W x) x := by
      simpa using hWd 1 (by decide) x hx0
    have hc : HasDerivAt (convolution (deriv W) V b)
        (V (x-b)*deriv W b+convolution (iteratedDeriv 2 W) V b x) x := by
      simpa using qC 1 (by decide) x hx
    have H := ((h1.add (hc.const_mul r)).const_mul r).div_const d
    have HH : HasDerivAt D
        (r*(iteratedDeriv 2 W x+r*(V (x-b)*deriv W b+convolution (iteratedDeriv 2 W) V b x))/d -
          r*V (x-b)) x :=
      (H.sub ((qB x hx).const_mul r)).congr_of_eventuallyEq (Eventually.of_forall (fun _ => by rfl))
    have hCoeff : r*(iteratedDeriv 2 W x+r*(V (x-b)*deriv W b+convolution (iteratedDeriv 2 W) V b x))/d -
        r*V (x-b) = E x := by dsimp [E]; ring
    rwa [hCoeff] at HH
  have hEG (x : ℝ) (hx0 : 0 < x) (hx : x ≠ b) : HasDerivAt E (G x) x := by
    have h1 := hWd 2 (by decide) x hx0
    have h2 := ((qV x hx).const_mul r).mul_const (deriv W b)
    have hc := (qC 2 (by decide) x hx).const_mul r
    have H := (((h1.add h2).add hc).const_mul r).div_const d
    have HH : HasDerivAt E
        (r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
          r*(V (x-b)*iteratedDeriv 2 W b+convolution (iteratedDeriv 3 W) V b x))/d -
          r*deriv V (x-b)) x :=
      (H.sub ((qV x hx).const_mul r)).congr_of_eventuallyEq (Eventually.of_forall (fun _ => by rfl))
    have hCoeff : r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
        r*(V (x-b)*iteratedDeriv 2 W b+convolution (iteratedDeriv 3 W) V b x))/d -
          r*deriv V (x-b) = G x := by dsimp [G]; ring
    rwa [hCoeff] at HH
  intro x hx0 hx
  exact ⟨hFD x hx0 hx,hDE x hx0 hx,hEG x hx0 hx⟩
