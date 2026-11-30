-- Prove2me | solution 1 for NUS.MinimalNUS.rho_apply_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:20:20.394548+00:00
-- url     : https://prove2.me/submissions/87900422-2592-4792-940b-9c88b0f2e135

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing) {i j i' j' k : Fin n}
    (hEq : P.μ s(i, j) = s(i', j')) (h1 : k ≠ i) (h2 : k ≠ j) (h3 : k ≠ i') (h4 : k ≠ j') :
    S.rho P s(i, j) k = 0 := by
  simp only [rho, hEq, uvec_mk, Pi.sub_apply, Pi.add_apply, Pi.single_apply,
    if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  ring
end NUS.MinimalNUS
