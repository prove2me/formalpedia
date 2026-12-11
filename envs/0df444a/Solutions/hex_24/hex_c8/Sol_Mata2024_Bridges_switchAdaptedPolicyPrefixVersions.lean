-- Prove2me | solution 1 for Mata2024.Bridges.switchAdaptedPolicyPrefixVersions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:42.485409+00:00
-- url     : https://prove2.me/submissions/48da8a50-5c85-42b8-98b6-4fdcd07db7cd

import Theorems.hex_c7.hex_0a.Thm_Mata2024_Bridges_completedObservationRealVersion
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A) :
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ×E) → ℝ,
      (∀ t, Measurable (G t)) ∧ ∀ t, ∀ᵐ ω ∂S.Pmap i,
        A t ω = G t (fun s => (S.X s.val ω,S.H s.val ω)) := by
  have H := hS
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hF⟩ := H
  have go (t : ℝ≥0) :=
    Mata2024.Bridges.completedObservationRealVersion (S.Pmap i)
      (fun ω (s : Iic t) => (S.X s.val ω,S.H s.val ω)) (A t) (by
        rw [MeasurableSpace.comap_process_pi,← (hF i).2.2.2 t]
        exact hA t)
  choose g hm hg using go
  exact ⟨g,hm,hg⟩
