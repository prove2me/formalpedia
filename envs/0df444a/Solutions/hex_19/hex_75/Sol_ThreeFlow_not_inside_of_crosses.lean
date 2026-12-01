-- Prove2me | solution 1 for ThreeFlow.not_inside_of_crosses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:58.260424+00:00
-- url     : https://prove2.me/submissions/97c9ec10-f187-41c4-bd2e-b040f88ed5c7

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {A B : Finset V} {e : E} (h : Crosses M B e)
    (hBA : ∀ v ∈ B, v ∉ A ∨ ∀ w, w ∉ B → w ∉ A) : ¬ Inside M A e := by
  rintro ⟨h1, h2⟩
  rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rcases hBA _ h3 with h5 | h5
    · exact h5 h1
    · exact h5 _ h4 h2
  · rcases hBA _ h4 with h5 | h5
    · exact h5 h2
    · exact h5 _ h3 h1
end ThreeFlow
