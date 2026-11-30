-- Prove2me | solution 1 for SplitDihomotopy.spv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:23.940037+00:00
-- url     : https://prove2.me/submissions/8f2a6e8a-607a-4b6b-9027-253c6cfb7346

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I


set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}
namespace SplitDihomotopy
theorem _root_.solution {x y : X} {γ₁ γ₂ : Dipath x y} (F : Dipath.Dihomotopy γ₁ γ₂) (T s t : I) :
    SecondPartVerticallyDihomotopy F T (s, t) = F (⟨_, interp_left_mem_I T s⟩, t) := by
  show F (DirectedSnd T s, t) = F (_, t)
  rw [directedSnd_apply]
end SplitDihomotopy
