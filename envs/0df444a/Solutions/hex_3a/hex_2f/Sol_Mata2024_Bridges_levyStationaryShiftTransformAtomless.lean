-- Prove2me | solution 1 for Mata2024.Bridges.levyStationaryShiftTransformAtomless
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:12:23.896704+00:00
-- url     : https://prove2.me/submissions/96c2bf21-486d-40be-91be-bb4d7c1e3eb1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_4c.hex_3c.Thm_Mata2024_Bridges_independentStationarySumTimeAtomless
import Theorems.hex_a4.hex_5a.Thm_Mata2024_Bridges_deterministicShiftPastIndependent
import Theorems.hex_c0.hex_07.Thm_Mata2024_Bridges_deterministicShiftWholeLaw
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (μ : Measure ℝ) [SFinite μ]
    (hLevel : ∀ a : ℝ, ∀ᵐ s ∂μ, P {ω | M.X s.toNNReal ω=a}=0)
    (G : (ℝ≥0→ℝ)→ℝ) (hmG : Measurable G) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂μ,
      M.X s.toNNReal ω+G (fun u => M.X (s.toNNReal+u) ω-M.X s.toNNReal ω)≠a := by
  obtain ⟨E,hmE,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let p (ω : Ω) (u : ℝ≥0) := M.X u ω
  have hp : Measurable p := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  let X (z : Ω×ℝ) := E (p z.1,z.2.toNNReal)
  let Y (z : Ω×ℝ) (u : ℝ≥0) := E (p z.1,z.2.toNNReal+u)-X z
  have hmX : Measurable X := hmE.comp ((hp.comp measurable_fst).prodMk measurable_snd.real_toNNReal)
  have hmY : Measurable Y := measurable_pi_lambda _ (fun u =>
    (hmE.comp ((hp.comp measurable_fst).prodMk (measurable_snd.real_toNNReal.add_const u))).sub hmX)
  let J := P.map (G ∘ p)
  letI : IsProbabilityMeasure J := Measure.isProbabilityMeasure_map (hmG.comp hp).aemeasurable
  have hAll : ∀ᵐ ω ∂P, ∀ s, X (ω,s)=M.X s.toNNReal ω ∧
      Y (ω,s)=(fun u => M.X (s.toNNReal+u) ω-M.X s.toNNReal ω) := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    intro s
    have H (t : ℝ≥0) : E (p ω,t)=M.X t ω := hE (p ω) (fun u => (ho u).1) t
    refine ⟨H _,?_⟩
    funext u
    simp only [Y,X,H]
  have hLaw (s : ℝ) : P.map (fun ω => G (Y (ω,s)))=J := by
    let Z (ω : Ω) (u : ℝ≥0) := M.X (s.toNNReal+u) ω-M.X s.toNNReal ω
    have hm : Measurable Z := measurable_pi_lambda _ (fun u =>
      ((M.adapted (s.toNNReal+u)).mono (F.le _) le_rfl).sub
        ((M.adapted s.toNNReal).mono (F.le _) le_rfl))
    rw [Measure.map_congr (hAll.mono (fun ω h => congrArg G (h s).2))]
    change P.map (G ∘ Z)=P.map (G ∘ p)
    rw [← Measure.map_map hmG hm,← Measure.map_map hmG hp,
      Mata2024.Bridges.deterministicShiftWholeLaw M s.toNNReal]
  have hInd (s : ℝ) : (fun ω => X (ω,s)) ⟂ᵢ[P] (fun ω => G (Y (ω,s))) := by
    have H := Mata2024.Bridges.deterministicShiftPastIndependent M s.toNNReal (M.X s.toNNReal)
      (M.adapted s.toNNReal)
    have H₀ := H.comp measurable_id hmG
    exact H₀.congr (hAll.mono (fun ω h => (h s).1.symm))
      (hAll.mono (fun ω h => (congrArg G (h s).2).symm))
  have hX (x : ℝ) : ∀ᵐ s ∂μ,P {ω | X (ω,s)=x}=0 := by
    filter_upwards [hLevel x] with s h
    convert h using 1
    apply measure_congr
    filter_upwards [hAll] with ω ho
    change (X (ω,s)=x) = (M.X s.toNNReal ω=x)
    rw [(ho s).1]
  have H := Mata2024.Bridges.independentStationarySumTimeAtomless P μ X (G ∘ Y)
    hmX (hmG.comp hmY) J hLaw hInd hX a
  filter_upwards [H,hAll] with ω hJ ho
  exact hJ.mono (fun s hs => by simpa only [Function.comp_apply,(ho s).1,(ho s).2] using hs)
