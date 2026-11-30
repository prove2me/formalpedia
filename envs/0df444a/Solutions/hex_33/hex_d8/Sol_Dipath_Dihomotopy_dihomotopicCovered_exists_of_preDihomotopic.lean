-- Prove2me | solution 1 for Dipath.Dihomotopy.dihomotopicCovered_exists_of_preDihomotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:35.702593+00:00
-- url     : https://prove2.me/submissions/e65683bb-76c6-4333-b27f-e7a64fbfc00d

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_6f.hex_b8.Thm_DirectedMap_Dihomotopy_coveredPartwise_exists

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}
namespace Dipath.Dihomotopy
theorem _root_.solution (hX : X₀ ∪ X₁ = univ) (h : γ₁.PreDihomotopic γ₂)
  (X₀_open : IsOpen X₀) (X₁_open : IsOpen X₁) :
    ∃ (n m : ℕ), dihomotopicCovered hX γ₁ γ₂ n m := by
  rcases (DirectedMap.Dihomotopy.coveredPartwise_exists h.some.toDihomotopy hX X₀_open X₁_open) with ⟨n, m, hnm⟩
  exact ⟨n, m, h.some, hnm⟩
end Dipath.Dihomotopy
