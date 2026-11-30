-- Prove2me | Definitions.hex_20.hex_65.Def_Lean4_path_cover
-- name    : Lean4_path_cover
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:31:44.006673+00:00
-- url     : https://prove2.me/theorems/2065f761-b252-504f-8f61-8e5f08a41296
-- title:
--   path cover
-- statement:
--   Definitions and structural lemmas for path cover, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
namespace Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
def covered {x₀ x₁ : X} (_ : X₀ ∪ X₁ = univ) (γ : Dipath x₀ x₁) : Prop :=
  (range γ ⊆ X₀) ∨ (range γ ⊆ X₁)
namespace covered
variable {x₀ x₁ : X}
end covered
open covered
def covered_partwise (hX : X₀ ∪ X₁ = Set.univ) {x y : X} (γ : Dipath x y) (n : ℕ) : Prop :=
  match n with
  | Nat.zero => covered hX γ
  | Nat.succ n => covered hX (SplitDipath.FirstPart γ (Fraction.ofPos (show 0 < (n.succ + 1) by norm_num))) ∧
      covered_partwise hX (SplitDipath.SecondPart γ (Fraction.ofPos (show 0 < (n.succ + 1) by norm_num))) n
namespace covered_partwise
end covered_partwise
end Dipath


