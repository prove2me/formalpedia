-- Prove2me | solution 1 for Mata2024.Bridges.smoothTripleWithSource
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:45:14.496194+00:00
-- url     : https://prove2.me/submissions/ca20302a-41e6-4587-89e9-926a5c1b9808

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_da.hex_03.Thm_Mata2024_Bridges_positiveAverageWithSource
import Theorems.hex_f1.hex_d1.Thm_Noba2021_Bridges_positiveAverageIncreasesSmoothness
import Theorems.hex_5d.hex_28.Thm_Noba2021_Bridges_positiveAverageDerivativeCommutes
import Theorems.hex_d0.hex_c1.Thm_Noba2021_Bridges_positiveAverageDerivativeControl
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (β q ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hw : Slopes w β)
    (p : ℝ → ℝ) (hp : MonotoneOn p (Ici 0))
    (hG : ∀ x > 0, generator M w d e x-q*w x+p x ≤ 0) :
    ∃ G : ℝ → ℝ, Slopes G β ∧ LipschitzWith (⟨β,hβ.le⟩:ℝ≥0) G ∧ ContDiff ℝ 3 G ∧
      (∀ x, |G x-w x| ≤ 6*β*ε) ∧
      (∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
        (∀ x, |iteratedDeriv 2 G x|≤B₂) ∧ (∀ x, |iteratedDeriv 3 G x|≤B₃)) ∧
      ∀ x ≥ 0, generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x+p x ≤ 0 := by
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  let A (f : ℝ → ℝ) (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
  let V := A w
  let U := A V
  let G := A U
  have hwL : LipschitzWith L w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |w x-w y| ≤ β*|x-y|
    exact (Noba2021.Bridges.controlSlopeConsequences w β hβ.le hw).1 x y
  obtain ⟨hV,hVS,hVL,hVD,hVE⟩ := Noba2021.Bridges.positiveAverageRetainsClass w β ε hβ hε hw
  obtain ⟨hU,hUS,hUL,hUD,hUE⟩ := Noba2021.Bridges.positiveAverageRetainsClass V β ε hβ hε hVS
  obtain ⟨hGc,hGS,hGL,hGD,hGE⟩ := Noba2021.Bridges.positiveAverageRetainsClass U β ε hβ hε hUS
  have hgV := Mata2024.Bridges.positiveAverageWithSource M hBig w d e hw₁ hw₂ L hwL q ε hε p hp hG
  have hgU := Mata2024.Bridges.positiveAverageWithSource M hBig V (deriv V) (deriv (deriv V))
    hV.1 (fun _ => hV) L hVL q ε hε p hp (fun x hx => (hgV x hx.le).2)
  have hgG := Mata2024.Bridges.positiveAverageWithSource M hBig U (deriv U) (deriv (deriv U))
    hU.1 (fun _ => hU) L hUL q ε hε p hp (fun x hx => (hgU x hx.le).2)
  have hV₁ : ContDiff ℝ 1 V := by
    simpa [V,A] using Noba2021.Bridges.positiveAverageIncreasesSmoothness w ε 0 (contDiff_zero.mpr hw₁.1)
  have hU₂ : ContDiff ℝ 2 U := by
    simpa [U,A] using Noba2021.Bridges.positiveAverageIncreasesSmoothness V ε 1 hV₁
  have hG₃ : ContDiff ℝ 3 G := by
    simpa [G,A] using Noba2021.Bridges.positiveAverageIncreasesSmoothness U ε 2 hU₂
  have hU₁ : ContDiff ℝ 1 U := hU₂.of_le (by norm_num)
  have hD₂ : iteratedDeriv 2 G = deriv (A (deriv U)) := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [show deriv G = A (deriv U) from Noba2021.Bridges.positiveAverageDerivativeCommutes U ε hU₁]
  let K := 2*L/ε.toNNReal
  let K' := 2*K/ε.toNNReal
  have HD := Noba2021.Bridges.positiveAverageDerivativeControl (deriv U) ε hε K hUD
  have hD₂L : LipschitzWith K' (iteratedDeriv 2 G) := hD₂.symm ▸ HD.2
  have hD₂b (x : ℝ) : |iteratedDeriv 2 G x|≤(K:ℝ) := by rw [hD₂]; exact HD.1 x
  have hD₃b (x : ℝ) : |iteratedDeriv 3 G x|≤(K':ℝ) := by
    rw [show (3:ℕ)=2+1 by rfl,iteratedDeriv_succ,← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hD₂L
  refine ⟨G,hGS,hGL,hG₃,?_,⟨K,K',K.coe_nonneg,K'.coe_nonneg,hD₂b,hD₃b⟩,?_⟩
  · intro x
    have H := abs_add_le (G x-U x) ((U x-V x)+(V x-w x))
    have H' := abs_add_le (U x-V x) (V x-w x)
    rw [show (G x-U x)+((U x-V x)+(V x-w x))=G x-w x by ring] at H
    have B₁ : |G x-U x| ≤ 2*β*ε := hGE x
    have B₂ : |U x-V x| ≤ 2*β*ε := hUE x
    have B₃ : |V x-w x| ≤ 2*β*ε := hVE x
    linarith
  · intro x hx
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact (hgG x hx).2
