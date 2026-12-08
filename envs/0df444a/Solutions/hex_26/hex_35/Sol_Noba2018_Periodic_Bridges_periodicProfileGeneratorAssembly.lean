-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.periodicProfileGeneratorAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:42:17.154533+00:00
-- url     : https://prove2.me/submissions/0db74da8-8ec8-4797-a80c-32b1c9800258

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_16.hex_5e.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombinationLocalJets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r b : ℝ) (W V : ℝ → ℝ) :
    let H (x : ℝ) := convolution W V b x-W b*Wbar V (x-b)
    let D (x : ℝ) := Wdouble V (x-b)
    (∀ x > 0, L.GeneratorIntegrable W x ∧ L.GeneratorIntegrable H x ∧
      L.GeneratorIntegrable D x) →
    (∀ x > 0, DifferentiableAt ℝ W x ∧ DifferentiableAt ℝ H x ∧
      DifferentiableAt ℝ D x) →
    (L.σ = 0 ∨ ∀ x > 0, DifferentiableAt ℝ (deriv W) x ∧
      DifferentiableAt ℝ (deriv H) x ∧ DifferentiableAt ℝ (deriv D) x) →
    (∀ x > 0, discountedGenerator L q W x = 0) →
    (∀ x > 0, discountedGenerator L (q+r) H x = if x ≤ b then 0 else W x-W b) →
    (∀ x > 0, discountedGenerator L (q+r) D x = if x ≤ b then 0 else x-b) →
    (∀ x ≤ b, H x = 0 ∧ D x = 0) →
    ∀ x > 0, discountedGenerator L q (profile L q r W V b) x =
      if x ≤ b then 0 else -r*(x-b+profile L q r W V b b-profile L q r W V b x) := by
  dsimp only
  let H (x : ℝ) := convolution W V b x-W b*Wbar V (x-b)
  let D (x : ℝ) := Wdouble V (x-b)
  let A (x : ℝ) := (1:ℝ)*W x+r*H x
  let c := r/(phi L (q+r)*g L q r W b)
  let F (x : ℝ) := c*A x+(-r)*D x
  intro hi hd hσ hW hH hD hz x hx
  have he : profile L q r W V b = F := by
    funext y
    dsimp [profile,F,c,A,H,D]
    ring
  obtain ⟨iW,iH,iD⟩ := hi x hx
  obtain ⟨dW,dH,dD⟩ := hd x hx
  have hNear : ∀ᶠ z in 𝓝 x, 0 < z := Ioi_mem_nhds hx
  have hDnear : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ W z ∧ DifferentiableAt ℝ H z :=
    hNear.mono fun z hz => ⟨(hd z hz).1,(hd z hz).2.1⟩
  have hAnear : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ D z :=
    hNear.mono fun z hz =>
      ⟨((hd z hz).1.const_mul 1).add ((hd z hz).2.1.const_mul r),(hd z hz).2.2⟩
  have hAD : deriv A =ᶠ[𝓝 x] fun z => (1:ℝ)*deriv W z+r*deriv H z := by
    filter_upwards [hDnear] with z hz
    dsimp [A]
    rw [deriv_fun_add (hz.1.const_mul 1) (hz.2.const_mul r),
      deriv_const_mul_field,deriv_const_mul_field]
  have hσ1 : L.σ = 0 ∨ ((∀ᶠ z in 𝓝 x, DifferentiableAt ℝ W z ∧ DifferentiableAt ℝ H z) ∧
      DifferentiableAt ℝ (deriv W) x ∧ DifferentiableAt ℝ (deriv H) x) :=
    hσ.imp_right fun h => ⟨hDnear,(h x hx).1,(h x hx).2.1⟩
  have hσ2 : L.σ = 0 ∨ ((∀ᶠ z in 𝓝 x, DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ D z) ∧
      DifferentiableAt ℝ (deriv A) x ∧ DifferentiableAt ℝ (deriv D) x) :=
    hσ.imp_right fun h => ⟨hAnear,(((h x hx).1.const_mul 1).add ((h x hx).2.1.const_mul r)).congr_of_eventuallyEq
      hAD,(h x hx).2.2⟩
  have h1 := Noba2018.Periodic.Bridges.discountedGeneratorLinearCombinationLocalJets L q x 1 r W H iW iH dW dH hσ1
  have h2 := Noba2018.Periodic.Bridges.discountedGeneratorLinearCombinationLocalJets L q x c (-r)
    A D h1.1 iD ((dW.const_mul 1).add (dH.const_mul r)) dD hσ2
  have hA1 : discountedGenerator L q A x = r*discountedGenerator L q H x := by
    have h1e := h1.2
    change discountedGenerator L q A x =
      1*discountedGenerator L q W x+r*discountedGenerator L q H x at h1e
    rw [h1e,hW x hx,mul_zero,zero_add]
  have hHq : discountedGenerator L q H x = discountedGenerator L (q+r) H x+r*H x := by
    unfold discountedGenerator
    ring
  have hDq : discountedGenerator L q D x = discountedGenerator L (q+r) D x+r*D x := by
    unfold discountedGenerator
    ring
  have hFb : F b = c*W b := by
    have H0 := hz b le_rfl
    change H b = 0 ∧ D b = 0 at H0
    simp only [F,A,H0.1,H0.2,mul_one,one_mul,mul_zero,add_zero,sub_zero]
  have h2e := h2.2
  change discountedGenerator L q F x = c*discountedGenerator L q A x+(-r)*discountedGenerator L q D x at h2e
  rw [he,h2e,hA1,hHq,hDq,hH x hx,hD x hx]
  by_cases hx' : x ≤ b
  · have H0 := hz x hx'
    change H x = 0 ∧ D x = 0 at H0
    simp [hx',H0.1,H0.2]
  · simp only [if_neg hx',hFb]
    dsimp [F,A]
    ring
