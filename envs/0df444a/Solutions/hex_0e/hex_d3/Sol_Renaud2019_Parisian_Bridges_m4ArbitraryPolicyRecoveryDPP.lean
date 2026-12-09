-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ArbitraryPolicyRecoveryDPP
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:20.040778+00:00
-- url     : https://prove2.me/submissions/1602561f-f1de-4467-a17b-bab0cecb9a69

import Theorems.hex_52.hex_a0.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanSequence
import Theorems.hex_e8.hex_ac.Thm_Renaud2019_Parisian_Bridges_m4ZeroValueGridUpper
import Theorems.hex_88.hex_01.Thm_Renaud2019_Parisian_Bridges_m4NegativeValueGridUpper
import Theorems.hex_e1.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4NegativeRecoveryFiniteBellmanLower
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Dynamic programming at strict recovery for the full, arbitrary-policy
Parisian value. Grids are used only to justify passage to the supremum;
the value is not restricted to Markov or deterministic controls. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hZero : killedUpValue L p q 0 0 = 1) :
    ∀ x ≤ 0, optimalValue L p q x =
      killedUpValue L p q x 0 * optimalValue L p q 0 := by
  intro x hx
  let N (n : ℕ) := (n+1)*(2:ℕ)^n
  let h (n : ℕ) : ℝ≥0 := ((2:ℝ≥0)^n)⁻¹
  let w (n : ℕ) (z : ℝ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
    (-q*(h n:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) (h n) ω).toReal))
  let C (n : ℕ) (F : ℝ → ℝ≥0∞) (z : ℝ) := ∫⁻ ω, w n z ω * F (z+L.X (h n) ω) ∂P
  let B (n : ℕ) : ℕ → ℝ → ℝ≥0∞ := Nat.rec (fun _ => 0) (fun _ F z =>
    ⨆ d : ℚ, if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 z then ENNReal.ofReal (d:ℝ)+C n F (z-(d:ℝ)) else 0)
  let V (n i : ℕ) := B n (N n-i)
  have hB (n j : ℕ) :
      Measurable (B n j) ∧ Monotone (B n j) ∧ (∀ z, B n j z ≠ ⊤) ∧
        ∀ z, B n (j+1) z = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 z),
          ENNReal.ofReal d+C n (B n j) (z-d) :=
    Bridges.m4FiniteBellmanSequence L (h n) p q hp.le hq j
  have hV (n i : ℕ) : Measurable (V n i) ∧ Monotone (V n i) ∧ ∀ z, V n i z ≠ ⊤ :=
    ⟨(hB n _).1,(hB n _).2.1,(hB n _).2.2.1⟩
  have hTerm (n : ℕ) (z : ℝ) : V n (N n) z = 0 := by simp [V,B]
  have hRec (n i : ℕ) (hi : i < N n) (z : ℝ) :
      V n i z = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 z), ENNReal.ofReal d+C n (V n (i+1)) (z-d) := by
    have H := (hB n (N n-(i+1))).2.2.2 z
    have hIdx : N n-(i+1)+1 = N n-i := by omega
    simpa only [V,hIdx] using H
  have hBell (n i : ℕ) (hi : i < N n) (z d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ max 0 z) :
      ENNReal.ofReal d+C n (V n (i+1)) (z-d) ≤ V n i z := by
    rw [hRec n i hi z]
    exact le_iSup_of_le d (le_iSup_of_le ⟨hd,hd'⟩ le_rfl)
  have hPos (n : ℕ) : 0 < h n := by unfold h; positivity
  have hLower (z : ℝ) (hz : z ≤ 0) (n : ℕ) :
      killedUpValue L p q z 0 * V n 0 0 ≤ optimalValue L p q z :=
    Bridges.m4NegativeRecoveryFiniteBellmanLower L hL z p q hz hp hq (h n) (hPos n)
      (N n) (V n) (hV n) (hTerm n) (hRec n)
  have hBound (n : ℕ) : V n 0 0 ≤ optimalValue L p q 0 := by
    simpa only [hZero,one_mul] using hLower 0 le_rfl n
  apply le_antisymm
  · exact Bridges.m4NegativeValueGridUpper L hL x p q hx hp hq V
      (fun n i => ⟨(hV n i).1,(hV n i).2.1⟩) hBound hBell
  · calc
      _ ≤ killedUpValue L p q x 0 * (⨆ n, V n 0 0) := mul_le_mul_right
        (Bridges.m4ZeroValueGridUpper L hL p q hp hq V (fun n i => ⟨(hV n i).1,(hV n i).2.1⟩) hBell) _
      _ = ⨆ n, killedUpValue L p q x 0 * V n 0 0 := ENNReal.mul_iSup _ _
      _ ≤ _ := iSup_le (hLower x hx)
