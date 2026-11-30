-- Prove2me | solution 1 for Dipath.Dihomotopy.dihomotopicCovered_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:36:31.615173+00:00
-- url     : https://prove2.me/submissions/fe2e1976-9692-4cbd-98c8-cb86ce3a4154

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_02.hex_63.Thm_DirectedMap_Dihomotopy_coveredPartwise_first_vpart
import Theorems.hex_fa.hex_3c.Thm_DirectedMap_Dihomotopy_coveredPartwise_second_vpart

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}
namespace Dipath.Dihomotopy
theorem _root_.solution {F : Dihomotopy γ₁ γ₂} (hX : X₀ ∪ X₁ = univ) {n m : ℕ}
  (hF : DirectedMap.Dihomotopy.coveredPartwise hX F.toDihomotopy n.succ m) :
    dihomotopicCovered hX γ₁ (F.eval (Fraction.ofPos (Nat.succ_pos n.succ))) 0 m ∧
    dihomotopicCovered hX (F.eval (Fraction.ofPos (Nat.succ_pos n.succ))) γ₂ n m := by
  constructor
  · exact ⟨_, DirectedMap.Dihomotopy.coveredPartwise_first_vpart hF⟩
  · exact ⟨_, DirectedMap.Dihomotopy.coveredPartwise_second_vpart hF⟩
end Dipath.Dihomotopy
