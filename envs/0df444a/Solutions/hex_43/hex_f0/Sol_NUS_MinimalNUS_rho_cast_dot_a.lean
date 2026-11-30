-- Prove2me | solution 1 for NUS.MinimalNUS.rho_cast_dot_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:21:30.158639+00:00
-- url     : https://prove2.me/submissions/8307dfc6-1fb5-44b6-a9ab-c27431cd3c3f

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_d3.hex_44.Thm_NUS_MinimalNUS_pairSum_a
import Theorems.hex_f7.hex_25.Thm_NUS_MinimalNUS_rho_cast_dot

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution (P : S.Pairing) (t : Sym2 (Fin n)) :
    (fun k => ((S.rho P t k : ℤ) : ZMod p)) ⬝ᵥ (fun i => S.a i) = 0 := by
  rw [rho_cast_dot, pairSum_a, pairSum_a, P.sumMap_fix, sub_self]
end NUS.MinimalNUS
