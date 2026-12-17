-- Prove2me | solution 1 for Young.Hybrid.omega0_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:25:21.318279+00:00
-- url     : https://prove2.me/submissions/05f6fff2-931a-42c6-ae4c-f9dd21fd515d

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

theorem solution {x : ℝ} (hx : x ∉ Set.Ioo (1 / 2 : ℝ) 2) : omega0 x = 0 := by
  unfold omega0
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with h | h
  · rw [rhoCut_of_le (by linarith), rhoCut_of_le (by linarith), sub_self]
  · rw [rhoCut_of_ge h, rhoCut_of_ge (by linarith), sub_self]
