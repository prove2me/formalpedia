-- Prove2me | solution 1 for Young.Hybrid.sum_omega0_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:08.734167+00:00
-- url     : https://prove2.me/submissions/719b2854-309e-4964-abc0-7fcc8b307cb4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

/-!
# A smooth dyadic partition of unity (blueprint, Prop. 5.5, Step 5)

`ω₀(x) = ρ(x) − ρ(2x)` with `ρ(x) = smoothTransition(2 − x)`, which is `1` for `x ≤ 1` and `0`
for `x ≥ 2`. Then `ω₀` is smooth with `tsupport ω₀ ⊆ [1/2, 2]` (`tsupport_omega0`), and the
dyadic sum telescopes: `∑_{j ≤ J+1} ω₀(2x/2^j) = 1` for `1/2 ≤ x ≤ 2^J` (`sum_omega0_eq_one`).
In `S_∞` it splits `D = m₁ − m₂` and `m₂` into dyadic ranges `V = 2^j/2` (the paper's `1 < V`
misses `D = 1`; starting at `V = 1/2` fixes it).
-/

open Finset
open scoped ContDiff

namespace Young.Hybrid





theorem rhoCut_of_le {x : ℝ} (hx : x ≤ 1) : rhoCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rhoCut_of_ge {x : ℝ} (hx : 2 ≤ x) : rhoCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)











end Young.Hybrid



open Finset
open scoped ContDiff
open Young
open Young.Hybrid

/-- **The dyadic partition of unity**: `∑_{j ≤ J+1} ω₀(2x/2^j) = 1` for `1/2 ≤ x ≤ 2^J`. -/
theorem solution {x : ℝ} (hx : 1 / 2 ≤ x) {J : ℕ} (hJ : x ≤ 2 ^ J) :
    ∑ j ∈ range (J + 2), omega0 (2 * x / 2 ^ j) = 1 := by
  have e : ∀ j : ℕ, omega0 (2 * x / 2 ^ j) =
      rhoCut (4 * x / 2 ^ (j + 1)) - rhoCut (4 * x / 2 ^ j) := fun j ↦ by
    unfold omega0
    congr 2
    · rw [pow_succ]; field_simp; ring
    · field_simp; ring
  simp_rw [e]
  rw [sum_range_sub (fun j ↦ rhoCut (4 * x / 2 ^ j)), pow_zero, div_one]
  rw [rhoCut_of_ge (x := 4 * x) (by linarith), sub_zero]
  refine rhoCut_of_le ?_
  rw [div_le_one (by positivity), pow_add]
  norm_num
  linarith
