-- Prove2me | solution 1 for FactorialHypergraph.not_dvd_deriv_of_dvd_fq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:42.493129+00:00
-- url     : https://prove2.me/submissions/6f7683f5-2bb7-4f77-89db-4d053b65f82f

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_35.hex_a8.Thm_FactorialHypergraph_four_mul_fq_add_five

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p i : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (h : p ∣ fq i) :
    ¬ p ∣ (2 * i + 3) := by
  intro hd
  have hsq : p ∣ (2 * i + 3) ^ 2 := dvd_pow hd (by norm_num)
  rw [← four_mul_fq_add_five] at hsq
  have h4 : p ∣ 4 * fq i := Dvd.dvd.mul_left h 4
  have h5 : p ∣ 5 := by
    have := Nat.dvd_sub hsq h4
    simpa using this
  exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
end FactorialHypergraph
