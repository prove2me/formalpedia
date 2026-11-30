-- Prove2me | solution 1 for DirectedMap.Dihomotopy.covered_of_coveredPartwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:03.552505+00:00
-- url     : https://prove2.me/submissions/4a343db0-51f3-46c6-9520-e72e17f2c4b0

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_94.hex_cb.Thm_UnitSubrectangle_mem_unitSquare


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {F : Dihomotopy f g} {hX : X₀ ∪ X₁ = univ} (hF : coveredPartwise hX F 0 0) :
    covered F hX := by
  unfold covered
  cases hF 0 0 zero_lt_one zero_lt_one
  case inl h =>
    left
    rintro x ⟨⟨t₀, t₁⟩, ht⟩
    rw [←ht]
    exact h ⟨(t₀, t₁), UnitSubrectangle.mem_unitSquare _, rfl⟩
  case inr h =>
    right
    rintro x ⟨⟨t₀, t₁⟩, ht⟩
    rw [←ht]
    exact h ⟨(t₀, t₁), UnitSubrectangle.mem_unitSquare _, rfl⟩
end DirectedMap.Dihomotopy
