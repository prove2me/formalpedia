-- Prove2me | solution 1 for ThreeFlow.roomy_of_cutOK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:02:01.896088+00:00
-- url     : https://prove2.me/submissions/a60d9540-e18c-492f-9e37-7daf67c54a91

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : CutOK d b) (h' : ¬ RootOK d (-b)) : Roomy d b := by
  unfold CutOK at h
  unfold RootOK at h'
  unfold Roomy
  push Not at h'
  rcases h with h | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · by_cases h6 : d = 6
    · subst h6
      have := h'.2.1 rfl
      exact Or.inr (Or.inl ⟨rfl, by simpa using this⟩)
    · by_cases h7 : d = 7
      · subst h7
        have := h'.2.2 rfl
        exact Or.inr (Or.inr ⟨rfl, by simpa using this⟩)
      · exact Or.inl (by omega)
  · omega
  · omega
end ThreeFlow
