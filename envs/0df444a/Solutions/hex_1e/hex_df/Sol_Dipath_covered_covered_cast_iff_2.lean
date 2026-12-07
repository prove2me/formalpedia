-- Prove2me | solution 2 for Dipath.covered.covered_cast_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:12.265561+00:00
-- url     : https://prove2.me/submissions/8c3bbb31-a082-4672-8861-5b8095bd3469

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
