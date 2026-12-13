-- Prove2me | solution 1 for ElliottHalberstam.psiMod_sub_thetaMod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:55.346871+00:00
-- url     : https://prove2.me/submissions/9d24083f-9a95-48f1-bda9-57f85bbc0035

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution (x : ℝ) (q : ℕ) (a : ZMod q) :
    psiMod x q a - thetaMod x q a = ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n := by
  have h1 := sum_filter_add_sum_filter_not
    ({n ∈ Ioc (0 : ℕ) ⌊x⌋₊ | ((n : ℕ) : ZMod q) = a}) Nat.Prime (fun n ↦ Λ n)
  rw [filter_filter, filter_filter] at h1
  have h2 : ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a ∧ n.Prime, Λ n
      = thetaMod x q a :=
    sum_congr rfl fun n hn ↦ vonMangoldt_apply_prime (mem_filter.1 hn).2.2
  have h3 : ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n
      = ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a ∧ ¬ n.Prime, Λ n := by
    rw [properPowers, ← filter_filter]
    exact sum_filter_of_ne fun n _ hne ↦ vonMangoldt_ne_zero_iff.1 hne
  rw [psiMod, ← h1, h2, h3]
  ring
