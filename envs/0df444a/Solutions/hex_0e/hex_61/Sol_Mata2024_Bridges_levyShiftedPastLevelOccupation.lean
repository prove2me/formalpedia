-- Prove2me | solution 1 for Mata2024.Bridges.levyShiftedPastLevelOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:45:57.554505+00:00
-- url     : https://prove2.me/submissions/96fafe7b-bbf8-45da-b701-2a1ca36835d8

import Theorems.hex_be.hex_13.Thm_Mata2024_Bridges_rawLevyFixedLevelOccupation
import Theorems.hex_a4.hex_5a.Thm_Mata2024_Bridges_deterministicShiftPastIndependent
import Theorems.hex_c0.hex_07.Thm_Mata2024_Bridges_deterministicShiftWholeLaw
import Theorems.hex_40.hex_c6.Thm_Mata2024_Bridges_independentShiftedOccupationAtomless
import Theorems.hex_72.hex_aa.Thm_Mata2024_Bridges_positiveTimeTranslation
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hLevel : ∀ a : ℝ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), P {ω | M.X t.toNNReal ω = a} = 0)
    (s : ℝ≥0) (A : Ω→ℝ) (hA : Measurable[F s] A) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (s:ℝ)),
      A ω-(M.X t.toNNReal ω-M.X s ω) ≠ a := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let Y (ω : Ω) (u : ℝ≥0) := M.X (s+u) ω-M.X s ω
  let D := P.map (fun ω u => M.X u ω)
  have hmY : Measurable Y := measurable_pi_lambda _ (fun u =>
    ((M.adapted (s+u)).mono (F.le _) le_rfl).sub ((M.adapted s).mono (F.le _) le_rfl))
  have hInd : A ⟂ᵢ[P] Y := Mata2024.Bridges.deterministicShiftPastIndependent M s A hA
  have he : P.map Y = D := Mata2024.Bridges.deterministicShiftWholeLaw M s
  obtain ⟨G,hmG,hG,hNull⟩ := Mata2024.Bridges.rawLevyFixedLevelOccupation M μ hLevel
  let g (z : (ℝ≥0→ℝ)×ℝ) := G (z.2.toNNReal,z.1)
  have hmg : Measurable g := hmG.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have H := Mata2024.Bridges.independentShiftedOccupationAtomless P μ A Y (hA.mono (F.le s) le_rfl)
    hmY hInd g hmg (fun b => by rw [he]; exact hNull b) a
  have H' := (Measure.ae_prod_iff_ae_ae
    ((measurableSet_eq_fun (((hA.mono (F.le s) le_rfl).comp measurable_fst).sub
      (hmg.comp ((hmY.comp measurable_fst).prodMk measurable_snd))) (show Measurable (fun _ : Ω×ℝ => a) from measurable_const)).compl)).mp H
  have hShift := Mata2024.Bridges.positiveTimeTranslation (s:ℝ)
  filter_upwards [H',M.levy.cadlag_ae] with ω ho hc
  have hYC (t : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici t) t :=
    (((hc (s+t)).1).comp (f := fun u : ℝ≥0 => s+u)
      (continuous_const.add continuous_id).continuousWithinAt
      (fun _ hu => add_le_add (le_refl s) hu)).sub_const (M.X s ω)
  have hEq (u : ℝ≥0) : G (u,Y ω) = M.X (s+u) ω-M.X s ω := hG _ hYC u
  let f (t : ℝ) := A ω-G ((t-(s:ℝ)).toNNReal,Y ω)
  have hmF : Measurable f := measurable_const.sub (hmG.comp
    ((measurable_real_toNNReal.comp (measurable_id.sub_const _)).prodMk measurable_const))
  have hμ : ∀ᵐ t ∂volume.restrict (Ioi (s:ℝ)), f t ≠ a := by
    have hm : Measurable (fun t : ℝ => (s:ℝ)+t) := measurable_const.add measurable_id
    have H : MeasurableSet {t | f t ≠ a} := (measurableSet_eq_fun hmF measurable_const).compl
    rw [← hShift,ae_map_iff hm.aemeasurable H]
    simpa [f,g,μ] using ho
  filter_upwards [hμ,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(s:ℝ)))] with t h ht
  have hst : 0 ≤ t-(s:ℝ) := sub_nonneg.mpr ht.le
  have e : s+(t-(s:ℝ)).toNNReal = t.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add,Real.coe_toNNReal _ hst,Real.coe_toNNReal _ (s.coe_nonneg.trans ht.le)]
    ring
  simpa only [f,hEq,e] using h
