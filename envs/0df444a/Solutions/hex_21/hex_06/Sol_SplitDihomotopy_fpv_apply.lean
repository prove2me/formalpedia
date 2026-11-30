-- Prove2me | solution 1 for SplitDihomotopy.fpv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:21.447644+00:00
-- url     : https://prove2.me/submissions/526489ad-d102-4743-af07-0e4280f372ed

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy

set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}
namespace SplitDihomotopy
theorem _root_.solution {x y : X} {γ₁ γ₂ : Dipath x y} (F : Dipath.Dihomotopy γ₁ γ₂) (T s t : I) :
    FirstPartVerticallyDihomotopy F T (s, t) = F (T * s, t) := by
  show F (DirectedFst T s, t) = F (T * s, t)
  rw [directedFst_apply]
  rfl
end SplitDihomotopy
