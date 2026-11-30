-- Prove2me | solution 1 for FactorialHypergraph.dvd_fq_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:05.841514+00:00
-- url     : https://prove2.me/submissions/425d44f0-6841-4bab-9518-4cc1bd1780e9

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_57.hex_8f.Thm_FactorialHypergraph_fq_modEq


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m a : ℕ} (hdvd : m ∣ fq a) (t : ℕ) : m ∣ fq (a + m * t) := by
  have h : a + m * t ≡ a [MOD m] := by
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  exact Nat.modEq_zero_iff_dvd.mp ((fq_modEq h).trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
end FactorialHypergraph
