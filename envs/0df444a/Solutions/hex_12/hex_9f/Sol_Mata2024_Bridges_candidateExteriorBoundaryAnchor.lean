-- Prove2me | solution 1 for Mata2024.Bridges.candidateExteriorBoundaryAnchor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:17:42.790604+00:00
-- url     : https://prove2.me/submissions/82829566-016b-453f-a56f-b20801188ec0

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_58.hex_ce.Thm_Mata2024_Bridges_mataClineToNoba
import Theorems.hex_78.hex_4d.Thm_Mata2024_Bridges_generatorContinuityFromUnitMoment
import Theorems.hex_f3.hex_a3.Thm_Noba2021_Bridges_interiorAeNonnegativeBoundary
import Theorems.hex_dc.hex_75.Thm_Noba2021_Bridges_continuousDensityNonpositive
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a α r : ℝ) (ha : 0<a)
    (f d e w : ℝ→ℝ) (hd : Measurable d) (h₁ : Cline1 f d)
    (h₂ : ¬BV M → Cline2 f d e) (hW : ContinuousOn w (Ioi 0))
    (hAnti : AntitoneOn d (Ioi 0))
    (hG : ∀ x∈Ioc 0 a,generator M f d e x-α*f x+r*w x=0) :
    0 ≤ generator M f d (fun _ => 0) a-α*f a+r*w a := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let J (x : ℝ) := ∫ z,jumpIntegrand f d x z ∂M.ν
  let K (x : ℝ) := M.γ*d x+J x-α*f x+r*w x
  let σ : ℝ := (M.σ2:ℝ)/2
  have H (x : ℝ) (hx : x∈Ioc 0 a) : K x+σ*e x=0 := by
    have H := hG x hx
    dsimp [K,J,σ,generator] at *
    linarith
  suffices 0 ≤ K a by simpa only [K,J,generator, mul_zero,add_zero]
  rcases eq_or_lt_of_le (show 0≤σ by unfold σ; positivity) with hz|hp
  · have H := H a ⟨ha,le_rfl⟩
    rw [← hz,zero_mul,add_zero] at H
    exact H.ge
  have hUBV : ¬BV M := by
    intro h
    have H : σ=0 := by simp [σ,h.1]
    exact hp.ne' H
  obtain ⟨N₁,N₂⟩ := Mata2024.Bridges.mataClineToNoba f d e hd h₁
  have N₂' : ¬Noba2021.BV N → Noba2021.Cline2 f d e := fun hb => N₂ (h₂ hb)
  have hC := N₂' hUBV
  have hJ : ContinuousOn J (Ioi 0) :=
    (Mata2024.Bridges.generatorContinuityFromUnitMoment P F N hM f d e N₁ N₂').2 hUBV
  have hK : ContinuousOn K (Ioi 0) :=
    (((h₁.2.1.const_mul M.γ).add hJ).sub (h₁.1.continuousOn.const_mul α)).add (hW.const_mul r)
  have hEc : ContinuousOn e (Ioo 0 a) := by
    refine (((hK.mono Ioo_subset_Ioi_self).neg).div_const σ).congr ?_
    intro x hx
    apply (eq_div_iff hp.ne').mpr
    rw [mul_comm]
    change σ*e x = -K x
    exact eq_neg_of_add_eq_zero_right (H x ⟨hx.1,hx.2.le⟩)
  have heN := Noba2021.Bridges.continuousDensityNonpositive d e a hC.2.2.2 hAnti hEc
  apply Noba2021.Bridges.interiorAeNonnegativeBoundary K a ha ((hK a ha).continuousAt (Ioi_mem_nhds ha))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have Hm := mul_nonpos_of_nonneg_of_nonpos hp.le (heN x hx)
  linarith [H x ⟨hx.1,hx.2.le⟩]
