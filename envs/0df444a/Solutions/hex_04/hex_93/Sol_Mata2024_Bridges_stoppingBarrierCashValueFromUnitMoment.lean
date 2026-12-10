-- Prove2me | solution 1 for Mata2024.Bridges.stoppingBarrierCashValueFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:17:23.849183+00:00
-- url     : https://prove2.me/submissions/453c5114-c49c-438f-a3f3-4d8f5cee3bd4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_a9.Thm_Noba2021_Bridges_stoppingBarrierCashHarmonic
import Theorems.hex_0f.hex_27.Thm_Noba2021_Bridges_canonicalBarrierCashMatchesModel
import Theorems.hex_15.hex_ec.Thm_Noba2021_Bridges_finiteCashDisintegrationToReal
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F) (hM : Integrable (M.X 1) P)
    (a q x β : ℝ) (ha : 0 < a) (hq : 0 < q)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t:WithTop ℝ≥0)<τ ω → x+M.X t ω∈Icc 0 a)
    (hValue : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      τ ω=(s:WithTop ℝ≥0) → U ω=x+M.X s ω) :
    Integrable (fun ω => Noba2021.disc q (τ ω)*Noba2021.v M q β a (U ω)) P ∧
    Noba2021.v M q β a x = ∫ ω, Noba2021.disc q (τ ω)*Noba2021.v M q β a (U ω) ∂P := by
  let dl (y : ℝ) := dividendNPV P q (barrier M a y)
  let dr (y : ℝ) := injectionNPV P q (barrier M a y)
  let b (ω : Ω) := disc q (τ ω)
  obtain ⟨hl,hr⟩ := Noba2021.Bridges.stoppingBarrierCashHarmonic M a q x ha hq τ hτ U hU hBefore hValue
  obtain ⟨K,L,hK,hL,_,hKL⟩ := Noba2021.Bridges.canonicalBarrierCashMatchesModel M a q ha hq
  let W (ω : Ω) (t : ℝ≥0) := M.X t ω
  have hW : Measurable W := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hu : Measurable U := hU.mono hτ.measurableSpace_le le_rfl
  have h_dl : Measurable dl := by
    have H := (hK.comp (measurable_fst.prodMk (hW.comp measurable_snd))).lintegral_prod_right' (ν:=P)
    change Measurable (fun y : ℝ => ∫⁻ ω, K (y,W ω) ∂P) at H
    have he : (fun y : ℝ => ∫⁻ ω, K (y,W ω) ∂P)=dl := funext (fun y => (hKL y).1)
    exact he ▸ H
  have h_dr : Measurable dr := by
    have H := (hL.comp (measurable_fst.prodMk (hW.comp measurable_snd))).lintegral_prod_right' (ν:=P)
    change Measurable (fun y : ℝ => ∫⁻ ω, L (y,W ω) ∂P) at H
    have he : (fun y : ℝ => ∫⁻ ω, L (y,W ω) ∂P)=dr := funext (fun y => (hKL y).2)
    exact he ▸ H
  have hb : Measurable b := ((Noba2021.Bridges.discountContinuous q hq).measurable.comp
    hτ.measurable).mono hτ.measurableSpace_le le_rfl
  have hb₀ (ω : Ω) : 0 ≤ b ω := by unfold b disc; split_ifs <;> positivity
  have hf (y : ℝ) : dl y < ⊤ ∧ dr y < ⊤ := (Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F M hM q hq a y ha).2
  obtain ⟨hI,hE⟩ := Noba2021.Bridges.finiteCashDisintegrationToReal P b (dl ∘ U) (dl x)
    hb (h_dl.comp hu) hb₀ (fun ω => (hf (U ω)).1) (hf x).1 hl
  obtain ⟨hI',hE'⟩ := Noba2021.Bridges.finiteCashDisintegrationToReal P b (dr ∘ U) (dr x)
    hb (h_dr.comp hu) hb₀ (fun ω => (hf (U ω)).2) (hf x).2 hr
  have hF : (fun ω => disc q (τ ω)*v M q β a (U ω)) =
      fun ω => b ω*(dl (U ω)).toReal - β*(b ω*(dr (U ω)).toReal) := by
    funext ω
    unfold b dl dr v VL VR
    ring
  simp only [Function.comp_apply] at hI hI' hE hE'
  rw [hF]
  refine ⟨hI.sub (hI'.const_mul β),?_⟩
  rw [integral_sub hI (hI'.const_mul β),integral_const_mul,← hE,← hE']
  rfl
