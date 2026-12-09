-- Prove2me | solution 1 for Noba2021.Bridges.discountedInjectionChordGridLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:08.037483+00:00
-- url     : https://prove2.me/submissions/93dbb1b9-3b5c-473a-add2-2b955432b577

import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_5b.hex_81.Thm_Noba2021_Bridges_uniformGridRegulatorCellChord
import Theorems.hex_fd.hex_5f.Thm_Noba2021_Bridges_smoothInjectionChordLimit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (R Y w d : ℝ → ℝ) (q β T s ℓ : ℝ)
    (hT : 0 < T) (hs : s∈Ioc (0:ℝ) T)
    (hR : ContinuousWithinAt R (Ici s) s) (hRl : Tendsto R (𝓝[<] s) (𝓝 ℓ))
    (hY : ContinuousWithinAt Y (Ici s) s) (hY₀ : Y s=0)
    (hD : Continuous d) (hw : ∀ x, HasDerivAt w (d x) x)
    (hj : ℓ≤R s) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
    let l (n : ℕ) := (k n:ℝ)*δ n
    let u (n : ℕ) := ((k n:ℝ)+1)*δ n
    let y (n : ℕ) := Y (u n)
    let r (n : ℕ) := R (u n)-R (l n)
    (∀ n, 0<r n) →
    Tendsto (fun n => Real.exp (-q*u n)*((w (y n)-w (y n-r n))/r n-β)) atTop
      (𝓝 (Real.exp (-q*s)*((if R s=ℓ then d 0 else (w 0-w (ℓ-R s))/(R s-ℓ))-β))) := by
  dsimp only
  intro hr
  let δ (n : ℕ) := T/((n:ℝ)+1)
  let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
  let l (n : ℕ) := (k n:ℝ)*δ n
  let u (n : ℕ) := ((k n:ℝ)+1)*δ n
  let y (n : ℕ) := Y (u n)
  let r (n : ℕ) := R (u n)-R (l n)
  have he := (Noba2021.Bridges.uniformTimeGridEndpointLimits T s hT hs).2
  have hU : Tendsto u atTop (𝓝[Ici s] s) := he
  have hY' : Tendsto y atTop (𝓝 0) := by
    simpa only [y,hY₀,Function.comp_def] using hY.tendsto.comp hU
  have hR' : Tendsto r atTop (𝓝 (R s-ℓ)) :=
    Noba2021.Bridges.uniformGridRegulatorCellChord R T s ℓ hT hs hR hRl
  have hL := Noba2021.Bridges.smoothInjectionChordLimit w d hD hw y r hr hY' (R s-ℓ)
    (sub_nonneg.mpr hj) hR'
  have hDisc : Tendsto (fun n => Real.exp (-q*u n)) atTop (𝓝 (Real.exp (-q*s))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((hU.mono_right nhdsWithin_le_nhds).const_mul (-q)))
  simpa only [sub_eq_zero,neg_sub] using hDisc.mul (hL.sub_const β)
