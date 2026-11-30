-- Prove2me | solution 2 for FactorialHypergraph.not_dvd_deriv_of_dvd_fq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:02:45.571491+00:00
-- url     : https://prove2.me/submissions/99b57ddc-2836-4f1b-8223-24b338c13dc2

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {p i : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (h : p ∣ fq i) :
    ¬ p ∣ (2 * i + 3) := by
  intro hd
  have h5 : p ∣ 5 := by
    have e : (2 * i + 3) * (2 * i + 3) = 4 * fq i + 5 := by unfold fq; ring
    have h1 : p ∣ (2 * i + 3) * (2 * i + 3) := dvd_mul_of_dvd_left hd _
    rw [e] at h1
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h 4)).1 h1
  exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h5)

