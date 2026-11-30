-- Prove2me | solution 1 for NUS.sym2_surj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:09:27.503202+00:00
-- url     : https://prove2.me/submissions/adf9386b-3cce-455e-8998-f3dd5f4d484a

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice

set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {α : Type*} (z : Sym2 α) : ∃ x y, z = s(x, y) :=
  Sym2.ind (fun x y => ⟨x, y, rfl⟩) z
end NUS
