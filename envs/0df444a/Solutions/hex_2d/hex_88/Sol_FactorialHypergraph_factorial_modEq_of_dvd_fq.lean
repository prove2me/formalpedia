-- Prove2me | solution 1 for FactorialHypergraph.factorial_modEq_of_dvd_fq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:17.853637+00:00
-- url     : https://prove2.me/submissions/222c7c06-6951-431e-8967-e6b3d782441c

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Theorems.hex_01.hex_58.Thm_FactorialHypergraph_factorial_add_two_sub_factorial_int

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {i q : ℕ} (h : q ∣ fq i) :
    i.factorial ≡ (i + 2).factorial [MOD q] := by
  rw [Nat.modEq_iff_dvd, factorial_add_two_sub_factorial_int]
  have : (q : ℤ) ∣ ((fq i : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
  simp only [fq] at this
  push_cast at this ⊢
  exact Dvd.dvd.mul_left this _
end FactorialHypergraph
