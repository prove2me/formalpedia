-- Prove2me | solution 1 for ExoticMean.HahnBanach.coboundaries_le_annihilable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:26.532287+00:00
-- url     : https://prove2.me/submissions/75dd41cd-2abd-4c3c-a411-977d144200b1

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Theorems.hex_0a.hex_94.Thm_ExoticMean_HahnBanach_difference_annihilable

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace ExoticMean.HahnBanach
theorem _root_.solution (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V) :
    coboundaries R ≤ annihilable R e V := by
  apply Submodule.span_le.mpr
  rintro d ⟨a, x, rfl⟩
  exact difference_annihilable R e V he hV a x
end ExoticMean.HahnBanach
