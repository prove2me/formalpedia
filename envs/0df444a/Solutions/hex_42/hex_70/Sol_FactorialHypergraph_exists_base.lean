-- Prove2me | solution 1 for FactorialHypergraph.exists_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:10.130825+00:00
-- url     : https://prove2.me/submissions/7e894ae3-d3fb-4d89-80b8-39a30c0a1ed9

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution {c P : ℕ} (hP : 0 < P) (r : ℕ) :
    ∃ base : ℕ, c < base ∧ base ≤ c + 2 * P ∧ base % P = r % P := by
  refine ⟨P * (c / P) + P + r % P, ?_, ?_, ?_⟩
  · have h1 := Nat.div_add_mod c P
    have h2 : c % P < P := Nat.mod_lt _ hP
    omega
  · have h1 := Nat.div_add_mod c P
    have h2 : r % P < P := Nat.mod_lt _ hP
    omega
  · have hrw : P * (c / P) + P + r % P = r % P + (c / P + 1) * P := by ring
    rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_mod]
end FactorialHypergraph
