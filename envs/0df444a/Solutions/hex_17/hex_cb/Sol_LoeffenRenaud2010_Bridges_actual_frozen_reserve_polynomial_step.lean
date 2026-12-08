-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_frozen_reserve_polynomial_step
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:19:46.689534+00:00
-- url     : https://prove2.me/submissions/0bdf4e9a-f9fe-42ce-b3fd-aacbcb54b8be

import Theorems.hex_66.hex_ba.Thm_LoeffenRenaud2010_Bridges_actual_frozen_reserve_exponential_increment
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal BigOperators _root_.Classical
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    {ι : Type*} (I : Finset ι) (c θ : ι → ℝ) (hθ : ∀ i ∈ I, 0 ≤ θ i)
    (s t : ℝ≥0) (hst : s ≤ t) (x q : ℝ) (A : Set Ω)
    (hA : MeasurableSet[𝓕 s] A) :
    let p := fun z => ∑ i ∈ I, c i * Real.exp (θ i*z)
    let R := fun (r : ℝ≥0) w => x+X.X r w-rightLimit D s w
    let V := fun (r : ℝ≥0) w => Real.exp (-(q*(r:ℝ)))*p (R r w)
    let J := fun w => if w ∈ A then Real.exp (-(q*(s:ℝ))) *
      ∑ i ∈ I, c i*Real.exp (θ i*R s w) *
        (Real.exp (((t - s : ℝ≥0) : ℝ)*(X.ψ (θ i)-q))-1) else 0
    Integrable (fun w => if w ∈ A then V t w-V s w else 0) P ∧
      Integrable J P ∧
      (∫ w, if w ∈ A then V t w-V s w else 0 ∂P) = ∫ w, J w ∂P := by
  classical
  let R := fun (r : ℝ≥0) w => x+X.X r w-rightLimit D s w
  let E := fun i (r : ℝ≥0) w => Real.exp (-(q*(r:ℝ)))*Real.exp (θ i*R r w)
  let F := fun i w => if w ∈ A then E i t w-E i s w else 0
  let G := fun i w => if w ∈ A then E i s w*
    (Real.exp (((t - s : ℝ≥0) : ℝ)*(X.ψ (θ i)-q))-1) else 0
  let p := fun z => ∑ i ∈ I, c i*Real.exp (θ i*z)
  let V := fun (r : ℝ≥0) w => Real.exp (-(q*(r:ℝ)))*p (R r w)
  let J := fun w => if w ∈ A then Real.exp (-(q*(s:ℝ))) *
    ∑ i ∈ I, c i*Real.exp (θ i*R s w) *
      (Real.exp (((t - s : ℝ≥0) : ℝ)*(X.ψ (θ i)-q))-1) else 0
  have H (i : ι) (hi : i ∈ I) : Integrable (F i) P ∧ Integrable (G i) P ∧
      (∫ w, F i w ∂P) = ∫ w, G i w ∂P :=
    LoeffenRenaud2010.Bridges.actual_frozen_reserve_exponential_increment X D hD s t hst
      (θ i) (hθ i hi) x q A hA
  have hF : (fun w => if w ∈ A then V t w-V s w else 0) =
      fun w => ∑ i ∈ I, c i*F i w := by
    funext w
    by_cases hw : w ∈ A
    · simp [F,hw,V,p,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [E]
      ring
    · simp [F,hw]
  have hG : J = fun w => ∑ i ∈ I, c i*G i w := by
    funext w
    by_cases hw : w ∈ A
    · simp [J,G,hw,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [E]
      ring
    · simp [J,G,hw]
  change Integrable (fun w => if w ∈ A then V t w-V s w else 0) P ∧
    Integrable J P ∧ (∫ w, if w ∈ A then V t w-V s w else 0 ∂P) = ∫ w, J w ∂P
  rw [hF,hG]
  have Hf (i : ι) (hi : i ∈ I) : Integrable (fun w => c i*F i w) P := (H i hi).1.const_mul _
  have Hg (i : ι) (hi : i ∈ I) : Integrable (fun w => c i*G i w) P := (H i hi).2.1.const_mul _
  refine ⟨integrable_finsetSum _ Hf,integrable_finsetSum _ Hg,?_⟩
  rw [integral_finsetSum _ Hf,integral_finsetSum _ Hg]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul,integral_const_mul,(H i hi).2.2]
