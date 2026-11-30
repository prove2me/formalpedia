-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.adjR_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T17:06:24.325971+00:00
-- url     : https://prove2.me/submissions/84c69b3e-2c8f-45a7-8306-1306634bc4ca

import Definitions.hex_0d.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_OccDAdjA
import Definitions.hex_3a.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_OccDTensKStable
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_af.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_OccDAdjB
import Theorems.hex_a3.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_G2_adjR_unique
import Theorems.hex_d3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_G2_adjR_add
import Theorems.hex_58.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_G2_adjR_smul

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {ε : Fin n → Bool} {M : Submodule ℂ X} {ps : (Fin n → X) →ₗ[ℂ] X}
namespace ReciprocityTheory.ChartRestriction.DS.G2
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
end ReciprocityTheory.ChartRestriction.DS.G2
