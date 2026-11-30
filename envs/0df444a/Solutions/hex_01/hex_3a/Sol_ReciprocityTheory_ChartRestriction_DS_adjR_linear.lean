-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adjR_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:52:29.537275+00:00
-- url     : https://prove2.me/submissions/d7bdf0b5-e035-4f75-bde8-d705c83c9b4a

import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_49.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjB
import Theorems.hex_2e.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_adjR_unique
import Theorems.hex_cf.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_adjR_add
import Theorems.hex_5d.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_adjR_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {ε : Fin n → Bool} {M : Submodule ℂ X} {ps : (Fin n → X) →ₗ[ℂ] X}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {M' : Submodule ℂ X} (hex : ∀ x ∈ M', ∃ u, adjR ε M ps x u) :
    ∃ ι : X →ₗ[ℂ] (Fin n → X), ∀ x ∈ M', adjR ε M ps x (ι x) := by
  classical
  choose g hg using hex
  let φ : M' →ₗ[ℂ] (Fin n → X) :=
    { toFun := fun x => g x.1 x.2
      map_add' := fun x y => (adjR_unique (hg _ (x + y).2) (adjR_add (hg _ x.2) (hg _ y.2))).trans rfl
      map_smul' := fun r x => (adjR_unique (hg _ (r • x).2) (adjR_smul (hg _ x.2) r)).trans rfl }
  obtain ⟨ι, hι⟩ := LinearMap.exists_extend φ
  refine ⟨ι, fun x hx => ?_⟩
  have : ι x = g x hx := LinearMap.congr_fun hι ⟨x, hx⟩
  rw [this]
  exact hg x hx
end ReciprocityTheory.ChartRestriction.DS
