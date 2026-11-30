-- Prove2me | solution 1 for Dipath.covered_partwise.covered_partwise_of_equal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:34.940716+00:00
-- url     : https://prove2.me/submissions/876a47ec-a06f-40db-833f-00d2fa0be7eb

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover

set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise
namespace Dipath.covered_partwise
theorem _root_.solution (hX : X₀ ∪ X₁ = Set.univ) {x₀ x₁ : X} {γ₁ γ₂ : Dipath x₀ x₁} {n m : ℕ} (h : γ₁ = γ₂) (h' : n = m) (hγ₁ : covered_partwise hX γ₁ n) :
  covered_partwise hX γ₂ m := by subst_vars; exact hγ₁
end Dipath.covered_partwise
