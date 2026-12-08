-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.tilted_renewal_power_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:39:38.813175+00:00
-- url     : https://prove2.me/submissions/53413ee9-49e9-45b0-9c4c-14b007b5fed3

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convolution
import Theorems.hex_fb.hex_79.Thm_LoeffenRenaud2010_Bridges_tilted_renewal_power_convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped Convolution
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hf : IntegrableOn (fun y => Real.exp (-θ*y)*f y) (Ioi 0)) :
    ∀ n : ℕ, let F := fun x => Real.exp (-θ*x)*LoeffenRenaud2010.renewalPower f n x
      Integrable F ∧ (∫ x, F x) =
        (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y)^n / θ := by
  let K := (Ioi (0 : ℝ)).indicator (fun y => Real.exp (-θ*y)*f y)
  have hK : Integrable K := hf.integrable_indicator measurableSet_Ioi
  have hKi : (∫ y, K y) = (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y) :=
    integral_indicator measurableSet_Ioi
  intro n
  induction n with
  | zero =>
    let T := (Ici (0 : ℝ)).indicator (fun y => Real.exp (-θ*y))
    have hT : (fun x => Real.exp (-θ*x)*LoeffenRenaud2010.renewalPower f 0 x) = T := by
      funext x
      by_cases h : 0 ≤ x <;> simp [T,LoeffenRenaud2010.renewalPower,h]
    have hI : IntegrableOn (fun y => Real.exp (-θ*y)) (Ici (0 : ℝ)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0
    dsimp only
    rw [hT]
    refine ⟨hI.integrable_indicator measurableSet_Ici,?_⟩
    rw [show (∫ x,T x) = ∫ y in Ici (0 : ℝ), Real.exp (-θ*y) from integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_neg_of_pos hθ)]
    simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [LoeffenRenaud2010.Bridges.tilted_renewal_power_convolution f θ n]
    refine ⟨hK.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) ih.1,?_⟩
    rw [integral_convolution _ hK ih.1,ih.2]
    change (∫ y,K y) * ((∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y)^n/θ) = _
    rw [hKi,pow_succ]
    ring
