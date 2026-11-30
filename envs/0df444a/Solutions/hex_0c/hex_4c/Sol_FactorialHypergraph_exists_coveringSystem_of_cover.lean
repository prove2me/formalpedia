-- Prove2me | solution 1 for FactorialHypergraph.exists_coveringSystem_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:31:44.008365+00:00
-- url     : https://prove2.me/submissions/1d8824de-4d63-4f58-96e0-300e1dbc591a

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_5f.hex_a1.Thm_FactorialHypergraph_RainbowCover_log_modulus_eq_weight
import Theorems.hex_50.hex_e7.Thm_FactorialHypergraph_RainbowCover_exists_crt_class
import Theorems.hex_7f.hex_c0.Thm_FactorialHypergraph_mem_fiber


set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (C : RainbowCover L) :
    ∃ S : CoveringSystem L, S.Q = C.Q ∧ S.modulus = C.modulus ∧
      Real.log (S.modulus : ℝ) = C.weight := by
  obtain ⟨A, hA, hcop⟩ := C.exists_crt_class
  refine ⟨{ Q := C.Q, A := A
            prime_mem := C.prime_mem
            lt_mem := C.lt_mem
            mem_lt_factorial := C.mem_lt_factorial
            coprime := hcop
            hits := ?_
            covered := ?_ }, rfl, rfl, C.log_modulus_eq_weight⟩
  · intro q hq
    obtain ⟨k, hk⟩ := C.fiber_nonempty q hq
    rw [mem_fiber] at hk
    exact ⟨k, hk.1, (hA q hq).trans hk.2.symm⟩
  · intro k hk
    obtain ⟨q, hq, hkq⟩ := C.covers k hk
    rw [mem_fiber] at hkq
    exact ⟨q, hq, (hA q hq).trans hkq.2.symm⟩
end FactorialHypergraph
