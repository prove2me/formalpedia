-- Prove2me | solution 1 for DirectedMap.Dihomotopy.coveredPartwise_first_vpart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:29.965505+00:00
-- url     : https://prove2.me/submissions/a00525f5-a9d5-4398-bcc8-49c1a97e8237

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_54.hex_56.Thm_DirectedMap_Dihomotopy_fpv_subrectangle

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {x y : X} {γ₁ γ₂ : Dipath x y} {F : Dipath.Dihomotopy γ₁ γ₂}
  {hX : X₀ ∪ X₁ = univ} {n m : ℕ} (hF : coveredPartwise hX F.toDihomotopy n.succ m) :
    coveredPartwise hX (SplitDihomotopy.FirstPartVerticallyDihomotopy F
      (Fraction.ofPos (Nat.succ_pos n.succ))).toDihomotopy 0 m := by
  unfold coveredPartwise at hF
  unfold coveredPartwise
  intros i j hi hj
  obtain ⟨rfl⟩ : i = 0 := by linarith
  cases (hF 0 j (Nat.succ_pos n.succ) hj)
  case inl h => left; exact subset_trans (fpv_subrectangle _) h
  case inr h => right; exact subset_trans (fpv_subrectangle _) h
end DirectedMap.Dihomotopy
