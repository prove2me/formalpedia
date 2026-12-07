-- Prove2me | solution 1 for DarkKnights.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:34:00.433011+00:00
-- url     : https://prove2.me/submissions/46d846ba-8b8d-45d2-8d5d-7cc43bbddda2

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_bb.hex_73.Def_DarkKnights_ActiveBuyerModel

open MeasureTheory DarkKnights

theorem solution (α Z τ k b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hk : 0 < k) (hb : 0 ≤ b) :
    firmValue1 α Z τ k b 1 =
      -k + (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, z * k ^ α)
        - τ * ((1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, (z * k ^ α - b)) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set zR := b / k ^ α with hzR
  set S : Set ℝ := {z | zR ≤ z} with hS
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, b ≤ z * k ^ α ↔ zR ≤ z := fun z => (div_le_iff₀ hkα).symm
  have hact : ∀ z : ℝ, defaultAction (assetValue α z k) b (1 * b) =
      if zR ≤ z then Action.repay else Action.liquidate := by
    intro z
    unfold defaultAction assetValue
    have := hiff z
    by_cases h : zR ≤ z
    · rw [if_pos h, if_pos]; constructor <;> intros <;> linarith [this.2 h]
    · rw [if_neg h, if_neg, if_neg]
      · rintro ⟨h1, -⟩; exact h (this.1 (by linarith))
      · rintro ⟨h1, -⟩; exact h (this.1 (by linarith))
  have h1 : (fun z => debtPayoff (assetValue α z k) b (1 * b)
      + 1 * b * liqInd (assetValue α z k) b (1 * b)) = fun _ => b := by
    funext z; unfold debtPayoff liqInd; rw [hact z]
    by_cases h : zR ≤ z <;> simp [h]
  have h2 : (fun z => 1 * b * liqInd (assetValue α z k) b (1 * b))
      = fun z => b - S.indicator (fun _ => b) z := by
    funext z; unfold liqInd; rw [hact z]
    by_cases h : zR ≤ z
    · simp [h, S, Set.indicator_of_mem]
    · simp [h, S]
  have h3 : (fun z => equityPayoff (assetValue α z k) b (1 * b))
      = fun z => S.indicator (fun z => z * k ^ α) z - S.indicator (fun _ => b) z := by
    funext z; unfold equityPayoff assetValue
    have := hact z; unfold assetValue at this; rw [this]
    by_cases h : zR ≤ z
    · simp [h, S]
    · simp [h, S]
  have hI1 : IntegrableOn (S.indicator (fun z : ℝ => z * k ^ α)) (Set.Icc 0 Z) :=
    ((continuous_id.mul continuous_const).integrableOn_Icc).indicator hSm
  have hI2 : IntegrableOn (S.indicator (fun _ : ℝ => b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hc : IntegrableOn (fun _ : ℝ => b) (Set.Icc 0 Z) := continuous_const.integrableOn_Icc
  have hvol : (volume.real (Set.Icc (0 : ℝ) Z)) = Z := by
    simp [Real.volume_real_Icc_of_le hZ.le]
  have h4 : S.indicator (fun z => z * k ^ α - b)
      = fun z => S.indicator (fun z => z * k ^ α) z - S.indicator (fun _ => b) z := by
    funext z; by_cases h : z ∈ S <;> simp [h]
  unfold firmValue1 debtValue1 lenderGross1 cdsPrice1 expect
  rw [h1, h2, h3, integral_sub hc hI2, integral_sub hI1 hI2,
    ← setIntegral_indicator hSm, ← setIntegral_indicator hSm, h4, integral_sub hI1 hI2]
  simp only [setIntegral_const, hvol, smul_eq_mul]
  generalize (∫ a in Set.Icc 0 Z, S.indicator (fun z => z * k ^ α) a) = A
  generalize (∫ a in Set.Icc 0 Z, S.indicator (fun _ => b) a) = B
  field_simp
  ring
