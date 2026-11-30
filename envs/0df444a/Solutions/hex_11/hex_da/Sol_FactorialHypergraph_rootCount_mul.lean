-- Prove2me | solution 1 for FactorialHypergraph.rootCount_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:23:06.915477+00:00
-- url     : https://prove2.me/submissions/678fb758-ec88-4d3e-bb59-3265357e4c57

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_f1.hex_c1.Thm_FactorialHypergraph_rootCount_one
import Theorems.hex_ab.hex_64.Thm_FactorialHypergraph_rootCount_zero
import Theorems.hex_00.hex_0d.Thm_FactorialHypergraph_rootCount_mul_of_coprime

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (x y : ℕ) (h : Nat.Coprime x y) :
    rootCount (x * y) = rootCount x * rootCount y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have : y = 1 := by simpa [Nat.Coprime] using h
    subst this; simp [rootCount_zero, rootCount_one]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have : x = 1 := by simpa [Nat.Coprime] using h
    subst this; simp [rootCount_zero, rootCount_one]
  exact rootCount_mul_of_coprime hx.ne' hy.ne' h
end FactorialHypergraph
