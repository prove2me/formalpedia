-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_large_jump_forces_discounted_deficit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:24:41.472902+00:00
-- url     : https://prove2.me/submissions/78a56a9c-e1f1-452a-bb5b-78c37494f8e4

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q S K M : ℝ) (hq : 0 ≤ q) (hK : 0 < K) (hM : 0 ≤ M)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (T t : ℝ≥0) (ht : 0 < t) (htT : t ≤ T)
    (htR : (t : ℝ≥0∞) ≤ ruinTime X x D w)
    (hcap : x + Function.leftLim (fun u => X.X u w) t - D t w ≤ M)
    (hjump : X.X t w - Function.leftLim (fun u => X.X u w) t ≤
      -(2*(M+max (S/K) 0)+1)) :
    (t : ℝ≥0∞) = ruinTime X x D w ∧
      Real.exp (-q*(T : ℝ)) * (K/2) * (Function.leftLim (fun u => X.X u w) t-X.X t w) ≤
        -LoeffenRenaud2010.discountedTerminal X q x S K D w := by
  let l := Function.leftLim (fun u => X.X u w) t
  let z := l-X.X t w
  have hz : 2*(M+max (S/K) 0)+1 ≤ z := by dsimp [z,l]; linarith
  have hz0 : 0 < z := by linarith [le_max_right (S/K) 0]
  have hU : riskProcess X x D t w < 0 := by
    change x+X.X t w-D t w < 0
    dsimp [z,l] at hz
    linarith [le_max_right (S/K) 0]
  have hτ : (t : ℝ≥0∞) = ruinTime X x D w :=
    le_antisymm htR (iInf_le_of_le t (iInf_le_of_le hU le_rfl))
  refine ⟨hτ,?_⟩
  have hterm : LoeffenRenaud2010.terminalSurplus X x D w = x+X.X t w-D t w := by
    rw [LoeffenRenaud2010.terminalSurplus,← hτ]
    simp only [ENNReal.toNNReal_coe]
    rw [hD.2 w t ht hτ]
  have hSK : S ≤ K * max (S/K) 0 := by
    have H := mul_le_mul_of_nonneg_left (le_max_left (S/K) 0) hK.le
    have he : K*(S/K)=S := by field_simp [hK.ne']
    linarith
  have hweight : Real.exp (-q*(T : ℝ)) ≤ Real.exp (-q*(t : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast htT) (neg_nonpos.mpr hq))
  have hcoef : K/2*z ≤ -(S+K*LoeffenRenaud2010.terminalSurplus X x D w) := by
    rw [hterm]
    change x+l-D t w ≤ M at hcap
    nlinarith [mul_le_mul_of_nonneg_left hcap hK.le, mul_le_mul_of_nonneg_left hz hK.le,
      show X.X t w=l-z by dsimp [z]; ring]
  change Real.exp (-q*(T : ℝ))*(K/2)*z ≤ _
  rw [LoeffenRenaud2010.discountedTerminal,← hτ,if_neg ENNReal.coe_ne_top,ENNReal.coe_toReal]
  calc
    _ = Real.exp (-q*(T : ℝ))*(K/2*z) := by ring
    _ ≤ Real.exp (-q*(t : ℝ))*(K/2*z) :=
      mul_le_mul_of_nonneg_right hweight (mul_nonneg (by positivity) hz0.le)
    _ ≤ Real.exp (-q*(t : ℝ)) * (-(S+K*LoeffenRenaud2010.terminalSurplus X x D w)) :=
      mul_le_mul_of_nonneg_left hcoef (Real.exp_nonneg _)
    _ = _ := by ring
