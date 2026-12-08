-- Prove2me | solution 3 for Dipath.covered.covered_cast_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:43:11.470498+00:00
-- url     : https://prove2.me/submissions/5a502504-06b4-4d8c-8d94-ab99ca2d6c21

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
open Dipath.covered
variable {x₀ x₁ : X}
theorem solution {x₀' x₁' : X}  (γ : Dipath x₀ x₁) (hX : X₀ ∪ X₁ = univ) (hx₀ : x₀' = x₀) (hx₁ : x₁' = x₁) :
    covered hX γ ↔ covered hX (γ.cast hx₀ hx₁) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold covered; try unfold cast; first | tauto | simp_all | grind | aesop)
