-- Prove2me | solution 1 for Mata2024.Bridges.clippedBandPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:10:35.826652+00:00
-- url     : https://prove2.me/submissions/b8114d4e-bca8-4db0-9ad3-1461c0a37286

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α : ℝ) (hb : 0 < b) (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0)) :
    ∃ (g : ℝ→ℝ) (C : ℝ), 0 ≤ C ∧ Continuous g ∧ (∀ y, ‖g y‖≤C) ∧ EqOn g w (Icc 0 b) ∧
      (∀ y, g y=w (max 0 (min b y))) ∧
      ∀ x, fullOccupation M α x (barrier M b x) w=fullOccupation M α x (barrier M b x) g := by
  let c (x : ℝ) := max 0 (min b x)
  let g (x : ℝ) := w (c x)
  have hc (x : ℝ) : c x∈Icc 0 b := ⟨le_max_left _ _,max_le hb.le (min_le_left _ _)⟩
  have hm : Continuous g := hw.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun x => (hc x).1)
  have hwc : ContinuousOn (fun y => ‖w y‖) (Icc 0 b) :=
    continuous_norm.comp_continuousOn (hw.mono (fun _ hx => hx.1))
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hwc
  have hC0 := (norm_nonneg (w 0)).trans (hC (mem_image_of_mem _ (show (0:ℝ)∈Icc 0 b from ⟨le_rfl,hb.le⟩)))
  have he : EqOn g w (Icc 0 b) := fun x hx => by
    simp [g,c,min_eq_right hx.2,max_eq_right hx.1]
  refine ⟨g,C,hC0,hm,fun x => hC (mem_image_of_mem _ (hc x)),he,fun _ => rfl,?_⟩
  intro x
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have H := (Noba2021.reflection_exists P F N b x (Or.inl hb)).1.2
  unfold fullOccupation occupation
  apply integral_congr_ae
  filter_upwards [H] with ω ho
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  have hx : reserve M x (barrier M b x) t.toNNReal ω∈Icc 0 b := ho.1 _
  dsimp only
  rw [he hx]
