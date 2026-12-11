-- Prove2me | solution 1 for Mata2024.Bridges.switchWeightedRegimeBenchmarkMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:55:31.130103+00:00
-- url     : https://prove2.me/submissions/26fc78d7-aa15-46aa-ad17-c2a97f8c91cf

import Theorems.hex_b6.hex_a0.Thm_Mata2024_Bridges_switchDriverMarkChainIndep
import Theorems.hex_f1.hex_59.Thm_Mata2024_Bridges_switchWeightedConditionalCost
import Theorems.hex_f6.hex_77.Thm_Mata2024_Bridges_weightedHoldReward
import Theorems.hex_8c.hex_25.Thm_Mata2024_Bridges_exponentialLinearMoment
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j k : E) (hjk : j ≠ k) (a : ℝ)
    (G : ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞) (hg : Measurable G) (C : ℝ≥0∞) (hC : C < ⊤)
    (hD : ∀ t : ℝ≥0, (∫⁻ ω, G (t,fun u => (S.single j).X u ω) ∂S.Psingle j) ≤ C*(1+(t : ℝ≥0∞))) :
    let W := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ ω in {ω | S.state n ω = j ∧ S.state (n+1) ω = k},
        W n ω * G (S.hold n ω,S.driver (n,j) ω) ∂S.Pmap i)
      ≤ B * ∫⁻ ω,W n ω ∂S.Pmap i := by
  dsimp only
  have H := hS
  obtain ⟨_,_,_,_,hsDriver,_,_,_,_,hsDL,_,_,_⟩ := H
  let P := S.Pmap i
  let r := exitRate S j
  let w (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let B (n : ℕ) := {ω : Ω | S.state n ω = j ∧ S.state (n+1) ω = k}
  let c := ENNReal.ofReal (S.rate j k / r)
  have hr : 0 < r := (hS.2.2.1 j).2.2.2.1
  let ψ (t : ℝ) := C*(1+ENNReal.ofReal t)
  have hmψ₀ : Measurable (fun t : ℝ => 1+ENNReal.ofReal t) :=
    measurable_const.add ENNReal.measurable_ofReal
  have hmψ : Measurable ψ := hmψ₀.const_mul C
  have hp0 : (∫⁻ t : ℝ, ψ t ∂expMeasure r) = C*(1+ENNReal.ofReal r⁻¹) := by
    change (∫⁻ t : ℝ,C*(1+ENNReal.ofReal t) ∂expMeasure r) = _
    rw [lintegral_const_mul C hmψ₀,Mata2024.Bridges.exponentialLinearMoment r hr]
  let D := ∫⁻ t : ℝ, ψ t ∂expMeasure r
  have hDfin : D < ⊤ := by
    rw [show D = _ from hp0]
    exact ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨by simp,ENNReal.ofReal_lt_top⟩)
  refine ⟨c*D,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin,fun n => ?_⟩
  obtain ⟨_,hID,_⟩ := Mata2024.Bridges.switchDriverMarkChainIndep S hS i j k n
  let M := S.single j
  have hmX (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono ((S.Fsingle j).le _) le_rfl
  have hdm (t : ℝ≥0) :
      (∫⁻ f, G (t,f) ∂P.map (S.driver (n,j))) ≤ C*(1+(t : ℝ≥0∞)) := by
    have hg' : Measurable (fun f => G (t,f)) := hg.comp (measurable_const.prodMk measurable_id)
    have hmap := hsDL i n j
    rw [show P.map (S.driver (n,j)) = (S.Psingle j).map (fun ω u => M.X u ω) from hmap,
      lintegral_map hg' (measurable_pi_lambda _ hmX)]
    exact hD t
  have hdriver := Mata2024.Bridges.switchWeightedConditionalCost S hS i j k n a
    (S.driver (n,j)) (hsDriver n j) hID G hg
  change (∫⁻ ω in B n, w n ω*G (S.hold n ω,S.driver (n,j) ω) ∂P) =
    (∫⁻ ω in B n, w n ω*(∫⁻ f,G (S.hold n ω,f) ∂P.map (S.driver (n,j))) ∂P) at hdriver
  change (∫⁻ ω in B n, w n ω*G (S.hold n ω,S.driver (n,j) ω) ∂P) ≤ (c*D)*∫⁻ ω,w n ω ∂P
  rw [hdriver]
  calc
    _ ≤ ∫⁻ ω in B n, w n ω * ψ (S.hold n ω : ℝ) ∂P := by
      apply lintegral_mono
      intro ω
      apply mul_le_mul' le_rfl
      simpa only [ψ,ENNReal.ofReal_coe_nnreal] using hdm (S.hold n ω)
    _ = c * (∫⁻ ω in {ω | S.state n ω = j}, w n ω ∂P) * D :=
      Mata2024.Bridges.weightedHoldReward S hS i j k hjk n a ψ hmψ
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
