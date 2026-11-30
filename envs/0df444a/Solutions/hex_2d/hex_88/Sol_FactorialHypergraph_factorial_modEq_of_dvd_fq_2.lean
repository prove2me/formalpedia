-- Prove2me | solution 2 for FactorialHypergraph.factorial_modEq_of_dvd_fq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:02:43.435835+00:00
-- url     : https://prove2.me/submissions/c7fca385-3969-4cc5-b5ff-c6f0a9029c7b

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {i q : ℕ} (h : q ∣ fq i) :
    i.factorial ≡ (i + 2).factorial [MOD q] := by
  have hle : i.factorial ≤ (i + 2).factorial := Nat.factorial_le (by omega)
  have hid : (i + 2).factorial - i.factorial = i.factorial * fq i := by
    have h1 : (i + 2).factorial = (i + 2) * ((i + 1) * i.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [h1]; unfold fq
    have : (i + 2) * ((i + 1) * i.factorial) = i.factorial * (i ^ 2 + 3 * i + 1) + i.factorial := by ring
    rw [this]; omega
  exact (Nat.modEq_iff_dvd' hle).2 (hid ▸ dvd_mul_of_dvd_right h _)

