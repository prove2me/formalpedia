-- Prove2me | solution 1 for mem_connectedComponentIn_of_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:30:00.155077+00:00
-- url     : https://prove2.me/submissions/c60fb58c-5fb1-4997-a018-89d6f4034ed2

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Theorems.hex_4e.hex_6c.Thm_isOpen_connectedComponentIn_chart

set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace Y]
    (φ : OpenPartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source) (hSo : IsOpen S)
    {x z : X} (hz : z ∈ closure (connectedComponentIn S x)) (hzS : z ∈ S) :
    z ∈ connectedComponentIn S x := by
  have hW2open : IsOpen (connectedComponentIn S z) :=
    isOpen_connectedComponentIn_chart φ hS hSo z
  have hzW2 : z ∈ connectedComponentIn S z := mem_connectedComponentIn hzS
  obtain ⟨y, hyW2, hyW⟩ := mem_closure_iff.mp hz _ hW2open hzW2
  have h1 : connectedComponentIn S z = connectedComponentIn S y :=
    connectedComponentIn_eq hyW2
  have h2 : connectedComponentIn S x = connectedComponentIn S y :=
    connectedComponentIn_eq hyW
  rw [h2, ← h1]
  exact hzW2
