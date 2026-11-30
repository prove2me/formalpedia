-- Prove2me | solution 1 for GlobalTheory.FlagMeas.Model.covol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:16.362134+00:00
-- url     : https://prove2.me/submissions/50ee8fda-8f71-45f1-842c-ffd0269f6ad6

import Mathlib
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.Model
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Pointwise
namespace GlobalTheory.FlagMeas.Model
theorem _root_.solution {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] (D : Set G) (hD : IsFundamentalDomain Γ D μ)
    (hm : MeasurableSet D) (hc : ∀ x, ∃ γ ∈ (Γ : Set G), γ * x ∈ D) :
    covol (Γ : Set G) μ Set.univ = μ D := by
  apply le_antisymm
  · exact iInf_le_of_le D (iInf_le_of_le hm (iInf_le_of_le (fun x _ => hc x) le_rfl))
  · refine le_iInf fun D' => le_iInf fun hm' => le_iInf fun hc' => ?_
    rw [hD.measure_eq_tsum D']
    have : D ⊆ ⋃ g : Γ, (g • D' ∩ D) := by
      intro x hx
      obtain ⟨γ, hγ, h⟩ := hc' x trivial
      refine Set.mem_iUnion.2 ⟨(⟨γ, hγ⟩ : Γ)⁻¹, ?_, hx⟩
      rw [Set.mem_inv_smul_set_iff]
      exact h
    exact (measure_mono this).trans (measure_iUnion_le _)
end GlobalTheory.FlagMeas.Model
